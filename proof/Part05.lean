import BandData
namespace TotientBands
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option Elab.async false
private theorem all_8_80 : block verify 8 20480 = true := by decide +kernel
private theorem all_8_81 : block verify 8 20736 = true := by decide +kernel
private theorem all_8_82 : block verify 8 20992 = true := by decide +kernel
private theorem all_8_83 : block verify 8 21248 = true := by decide +kernel
private theorem all_8_84 : block verify 8 21504 = true := by decide +kernel
private theorem all_8_85 : block verify 8 21760 = true := by decide +kernel
private theorem all_8_86 : block verify 8 22016 = true := by decide +kernel
private theorem all_8_87 : block verify 8 22272 = true := by decide +kernel
private theorem all_8_88 : block verify 8 22528 = true := by decide +kernel
private theorem all_8_89 : block verify 8 22784 = true := by decide +kernel
private theorem all_8_90 : block verify 8 23040 = true := by decide +kernel
private theorem all_8_91 : block verify 8 23296 = true := by decide +kernel
private theorem all_8_92 : block verify 8 23552 = true := by decide +kernel
private theorem all_8_93 : block verify 8 23808 = true := by decide +kernel
private theorem all_8_94 : block verify 8 24064 = true := by decide +kernel
private theorem all_8_95 : block verify 8 24320 = true := by decide +kernel
private theorem all_9_40 : block verify 9 20480 = true := joinChecks all_8_80 all_8_81
private theorem all_9_41 : block verify 9 20992 = true := joinChecks all_8_82 all_8_83
private theorem all_9_42 : block verify 9 21504 = true := joinChecks all_8_84 all_8_85
private theorem all_9_43 : block verify 9 22016 = true := joinChecks all_8_86 all_8_87
private theorem all_9_44 : block verify 9 22528 = true := joinChecks all_8_88 all_8_89
private theorem all_9_45 : block verify 9 23040 = true := joinChecks all_8_90 all_8_91
private theorem all_9_46 : block verify 9 23552 = true := joinChecks all_8_92 all_8_93
private theorem all_9_47 : block verify 9 24064 = true := joinChecks all_8_94 all_8_95
private theorem all_10_20 : block verify 10 20480 = true := joinChecks all_9_40 all_9_41
private theorem all_10_21 : block verify 10 21504 = true := joinChecks all_9_42 all_9_43
private theorem all_10_22 : block verify 10 22528 = true := joinChecks all_9_44 all_9_45
private theorem all_10_23 : block verify 10 23552 = true := joinChecks all_9_46 all_9_47
private theorem all_11_10 : block verify 11 20480 = true := joinChecks all_10_20 all_10_21
private theorem all_11_11 : block verify 11 22528 = true := joinChecks all_10_22 all_10_23
theorem all_12_5 : block verify 12 20480 = true := joinChecks all_11_10 all_11_11
end TotientBands
