import BandData
namespace TotientBands
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option Elab.async false
private theorem all_8_112 : block verify 8 28672 = true := by decide +kernel
private theorem all_8_113 : block verify 8 28928 = true := by decide +kernel
private theorem all_8_114 : block verify 8 29184 = true := by decide +kernel
private theorem all_8_115 : block verify 8 29440 = true := by decide +kernel
private theorem all_8_116 : block verify 8 29696 = true := by decide +kernel
private theorem all_8_117 : block verify 8 29952 = true := by decide +kernel
private theorem all_8_118 : block verify 8 30208 = true := by decide +kernel
private theorem all_8_119 : block verify 8 30464 = true := by decide +kernel
private theorem all_8_120 : block verify 8 30720 = true := by decide +kernel
private theorem all_8_121 : block verify 8 30976 = true := by decide +kernel
private theorem all_8_122 : block verify 8 31232 = true := by decide +kernel
private theorem all_8_123 : block verify 8 31488 = true := by decide +kernel
private theorem all_8_124 : block verify 8 31744 = true := by decide +kernel
private theorem all_8_125 : block verify 8 32000 = true := by decide +kernel
private theorem all_8_126 : block verify 8 32256 = true := by decide +kernel
private theorem all_8_127 : block verify 8 32512 = true := by decide +kernel
private theorem all_9_56 : block verify 9 28672 = true := joinChecks all_8_112 all_8_113
private theorem all_9_57 : block verify 9 29184 = true := joinChecks all_8_114 all_8_115
private theorem all_9_58 : block verify 9 29696 = true := joinChecks all_8_116 all_8_117
private theorem all_9_59 : block verify 9 30208 = true := joinChecks all_8_118 all_8_119
private theorem all_9_60 : block verify 9 30720 = true := joinChecks all_8_120 all_8_121
private theorem all_9_61 : block verify 9 31232 = true := joinChecks all_8_122 all_8_123
private theorem all_9_62 : block verify 9 31744 = true := joinChecks all_8_124 all_8_125
private theorem all_9_63 : block verify 9 32256 = true := joinChecks all_8_126 all_8_127
private theorem all_10_28 : block verify 10 28672 = true := joinChecks all_9_56 all_9_57
private theorem all_10_29 : block verify 10 29696 = true := joinChecks all_9_58 all_9_59
private theorem all_10_30 : block verify 10 30720 = true := joinChecks all_9_60 all_9_61
private theorem all_10_31 : block verify 10 31744 = true := joinChecks all_9_62 all_9_63
private theorem all_11_14 : block verify 11 28672 = true := joinChecks all_10_28 all_10_29
private theorem all_11_15 : block verify 11 30720 = true := joinChecks all_10_30 all_10_31
theorem all_12_7 : block verify 12 28672 = true := joinChecks all_11_14 all_11_15
end TotientBands
