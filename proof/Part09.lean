import BandData
namespace TotientBands
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option Elab.async false
private theorem all_8_144 : block verify 8 36864 = true := by decide +kernel
private theorem all_8_145 : block verify 8 37120 = true := by decide +kernel
private theorem all_8_146 : block verify 8 37376 = true := by decide +kernel
private theorem all_8_147 : block verify 8 37632 = true := by decide +kernel
private theorem all_8_148 : block verify 8 37888 = true := by decide +kernel
private theorem all_8_149 : block verify 8 38144 = true := by decide +kernel
private theorem all_8_150 : block verify 8 38400 = true := by decide +kernel
private theorem all_8_151 : block verify 8 38656 = true := by decide +kernel
private theorem all_8_152 : block verify 8 38912 = true := by decide +kernel
private theorem all_8_153 : block verify 8 39168 = true := by decide +kernel
private theorem all_8_154 : block verify 8 39424 = true := by decide +kernel
private theorem all_8_155 : block verify 8 39680 = true := by decide +kernel
private theorem all_8_156 : block verify 8 39936 = true := by decide +kernel
private theorem all_8_157 : block verify 8 40192 = true := by decide +kernel
private theorem all_8_158 : block verify 8 40448 = true := by decide +kernel
private theorem all_8_159 : block verify 8 40704 = true := by decide +kernel
private theorem all_9_72 : block verify 9 36864 = true := joinChecks all_8_144 all_8_145
private theorem all_9_73 : block verify 9 37376 = true := joinChecks all_8_146 all_8_147
private theorem all_9_74 : block verify 9 37888 = true := joinChecks all_8_148 all_8_149
private theorem all_9_75 : block verify 9 38400 = true := joinChecks all_8_150 all_8_151
private theorem all_9_76 : block verify 9 38912 = true := joinChecks all_8_152 all_8_153
private theorem all_9_77 : block verify 9 39424 = true := joinChecks all_8_154 all_8_155
private theorem all_9_78 : block verify 9 39936 = true := joinChecks all_8_156 all_8_157
private theorem all_9_79 : block verify 9 40448 = true := joinChecks all_8_158 all_8_159
private theorem all_10_36 : block verify 10 36864 = true := joinChecks all_9_72 all_9_73
private theorem all_10_37 : block verify 10 37888 = true := joinChecks all_9_74 all_9_75
private theorem all_10_38 : block verify 10 38912 = true := joinChecks all_9_76 all_9_77
private theorem all_10_39 : block verify 10 39936 = true := joinChecks all_9_78 all_9_79
private theorem all_11_18 : block verify 11 36864 = true := joinChecks all_10_36 all_10_37
private theorem all_11_19 : block verify 11 38912 = true := joinChecks all_10_38 all_10_39
theorem all_12_9 : block verify 12 36864 = true := joinChecks all_11_18 all_11_19
end TotientBands
