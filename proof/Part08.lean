import BandData
namespace TotientBands
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option Elab.async false
private theorem all_8_128 : block verify 8 32768 = true := by decide +kernel
private theorem all_8_129 : block verify 8 33024 = true := by decide +kernel
private theorem all_8_130 : block verify 8 33280 = true := by decide +kernel
private theorem all_8_131 : block verify 8 33536 = true := by decide +kernel
private theorem all_8_132 : block verify 8 33792 = true := by decide +kernel
private theorem all_8_133 : block verify 8 34048 = true := by decide +kernel
private theorem all_8_134 : block verify 8 34304 = true := by decide +kernel
private theorem all_8_135 : block verify 8 34560 = true := by decide +kernel
private theorem all_8_136 : block verify 8 34816 = true := by decide +kernel
private theorem all_8_137 : block verify 8 35072 = true := by decide +kernel
private theorem all_8_138 : block verify 8 35328 = true := by decide +kernel
private theorem all_8_139 : block verify 8 35584 = true := by decide +kernel
private theorem all_8_140 : block verify 8 35840 = true := by decide +kernel
private theorem all_8_141 : block verify 8 36096 = true := by decide +kernel
private theorem all_8_142 : block verify 8 36352 = true := by decide +kernel
private theorem all_8_143 : block verify 8 36608 = true := by decide +kernel
private theorem all_9_64 : block verify 9 32768 = true := joinChecks all_8_128 all_8_129
private theorem all_9_65 : block verify 9 33280 = true := joinChecks all_8_130 all_8_131
private theorem all_9_66 : block verify 9 33792 = true := joinChecks all_8_132 all_8_133
private theorem all_9_67 : block verify 9 34304 = true := joinChecks all_8_134 all_8_135
private theorem all_9_68 : block verify 9 34816 = true := joinChecks all_8_136 all_8_137
private theorem all_9_69 : block verify 9 35328 = true := joinChecks all_8_138 all_8_139
private theorem all_9_70 : block verify 9 35840 = true := joinChecks all_8_140 all_8_141
private theorem all_9_71 : block verify 9 36352 = true := joinChecks all_8_142 all_8_143
private theorem all_10_32 : block verify 10 32768 = true := joinChecks all_9_64 all_9_65
private theorem all_10_33 : block verify 10 33792 = true := joinChecks all_9_66 all_9_67
private theorem all_10_34 : block verify 10 34816 = true := joinChecks all_9_68 all_9_69
private theorem all_10_35 : block verify 10 35840 = true := joinChecks all_9_70 all_9_71
private theorem all_11_16 : block verify 11 32768 = true := joinChecks all_10_32 all_10_33
private theorem all_11_17 : block verify 11 34816 = true := joinChecks all_10_34 all_10_35
theorem all_12_8 : block verify 12 32768 = true := joinChecks all_11_16 all_11_17
end TotientBands
