import OMAStatements.S_mo_456872
import Mathlib

open OMA.S_mo_456872

private def pick (k : ℕ) (w : Word 2) : ℂ := if deg w = 0 ∧ w.length = k then 1 else 0

private theorem tracePick (k : ℕ) : Trace (pick k) := by
  intro a b
  simp only [pick, List.length_append, deg, List.filter_append]
  by_cases ha : (List.filter (fun a : Letter 2 => a.2) a).length = 0
  · by_cases hb : (List.filter (fun a : Letter 2 => a.2) b).length = 0
    · simp [ha, hb, signC]
      grind
    · simp [ha, hb, signC]
  · by_cases hb : (List.filter (fun a : Letter 2 => a.2) b).length = 0
    · simp [ha, hb, signC]
    · simp [ha, hb, signC]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_456872.main) := by
  intro h
  specialize h 2 (by decide) [(0,false),(1,false),(0,true),(1,false),(1,false)] (pick 2) (pick 1) (tracePick 2) (tracePick 1)
  norm_num [nu, Fin.sum_univ_two, twice, cut, flipped, pick, signC, deg] at h
