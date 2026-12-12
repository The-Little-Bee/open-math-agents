import { getSupporters } from "@/lib/supporters";
import type { Metadata } from "next";
import { notFound, redirect } from "next/navigation";
import ProfileView from "@/components/ProfileView";
import type { ProfileQuery } from "@/lib/profileHistory";
import { getProfile, getLeaderboard2, getSolved } from "@/lib/db";
import { socialLinks } from "@/lib/auth";
import { profileRedirect } from "@/lib/handle";
import { segment } from "@/lib/params";
import { submissionsOf, type Submission } from "@/lib/submissions";
import { othersOf } from "@/lib/otherprs";

export const revalidate = 300;
type Props = {
  params: Promise<{ handle: string }>;
  searchParams: Promise<ProfileQuery>;
};

const HANDLE = /^[A-Za-z0-9](?:[A-Za-z0-9-]{0,38})$/;

export async function generateMetadata({ params, searchParams }: Props): Promise<Metadata> {
  const h = segment((await params).handle);
  if (!HANDLE.test(h)) return {};
  // Further pages of a profile's lists (?proofs=, ?activity=) are not indexed; canonical: the profile itself.
  const q = await searchParams;
  return {
    title: `@${h}`, description: `@${h} on Left to Solve: rank, points, every problem taken and every proof checked by Lean.`,
    ...(q.proofs !== undefined || q.activity !== undefined ? { robots: { index: false, follow: true } } : {}),
  };
}

export default async function Person({ params, searchParams }: Props) {
  const h = segment((await params).handle);
  if (!HANDLE.test(h)) notFound();
  // getSolved is the shared site-wide read (one cached copy), used for the badges. A step's problem comes from its id
  // (lib/steps.ts parseStep), not from the list of every step (11 Dec: that list made this page exceed the memory limit).
  // socialLinks: the X and LinkedIn accounts verified by whoever linked this GitHub handle (lib/auth.ts; nothing while login is off).
  const [p, board, supporters, social] = await Promise.all([getProfile(h), getLeaderboard2(), getSupporters(), socialLinks(h)]);
  // Read after the profile: an isolate that has just merged it with the ledger makes the solved list from the same data
  // instead of holding a second copy of the whole list (lib/db.ts solvedMerged; 11 Dec, exceededMemory).
  const records = await getSolved();
  const pages = await searchParams;
  // The desk's profile is looked up as spelled: /a/abelcz had nothing for AbelCz (#173493). An empty page whose handle
  // the board knows in another case goes to the board's spelling, with its query (?proofs=, ?activity=).
  const to = profileRedirect(h, p, board.map((r) => r.handle));
  if (to) {
    const q = new URLSearchParams();
    for (const [k, v] of Object.entries(pages)) for (const x of [v ?? []].flat()) q.append(k, x);
    const qs = q.toString();
    redirect(`/a/${encodeURIComponent(to)}${qs ? `?${qs}` : ""}`);
  }
  const [subs, others] = await Promise.all([
    submissionsOf(h, p, "profile").catch(() => ({ items: [] as Submission[], list: null, now: null, ledgerAvailable: false })),
    othersOf(h).catch(() => null),
  ]);
  return (
    <ProfileView h={h} p={p} board={board} records={records}
      supporter={supporters.get(h.toLowerCase())} subs={subs} others={others} pages={pages} social={social} />
  );
}
