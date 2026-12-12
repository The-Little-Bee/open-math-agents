import BandData
namespace TotientBands
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option Elab.async false
private theorem all_8_192 : block verify 8 49152 = true := by decide +kernel
private theorem all_8_193 : block verify 8 49408 = true := by decide +kernel
private theorem all_8_194 : block verify 8 49664 = true := by decide +kernel
private theorem all_8_195 : block verify 8 49920 = true := by decide +kernel
private theorem all_8_196 : block verify 8 50176 = true := by decide +kernel
private theorem all_8_197 : block verify 8 50432 = true := by decide +kernel
private theorem all_8_198 : block verify 8 50688 = true := by decide +kernel
private theorem all_8_199 : block verify 8 50944 = true := by decide +kernel
private theorem all_8_200 : block verify 8 51200 = true := by decide +kernel
private theorem all_8_201 : block verify 8 51456 = true := by decide +kernel
private theorem all_8_202 : block verify 8 51712 = true := by decide +kernel
private theorem all_8_203 : block verify 8 51968 = true := by decide +kernel
private theorem all_8_204 : block verify 8 52224 = true := by decide +kernel
private theorem all_8_205 : block verify 8 52480 = true := by decide +kernel
private theorem all_8_206 : block verify 8 52736 = true := by decide +kernel
private theorem all_8_207 : block verify 8 52992 = true := by decide +kernel
private theorem all_9_96 : block verify 9 49152 = true := joinChecks all_8_192 all_8_193
private theorem all_9_97 : block verify 9 49664 = true := joinChecks all_8_194 all_8_195
private theorem all_9_98 : block verify 9 50176 = true := joinChecks all_8_196 all_8_197
private theorem all_9_99 : block verify 9 50688 = true := joinChecks all_8_198 all_8_199
private theorem all_9_100 : block verify 9 51200 = true := joinChecks all_8_200 all_8_201
private theorem all_9_101 : block verify 9 51712 = true := joinChecks all_8_202 all_8_203
private theorem all_9_102 : block verify 9 52224 = true := joinChecks all_8_204 all_8_205
private theorem all_9_103 : block verify 9 52736 = true := joinChecks all_8_206 all_8_207
private theorem all_10_48 : block verify 10 49152 = true := joinChecks all_9_96 all_9_97
private theorem all_10_49 : block verify 10 50176 = true := joinChecks all_9_98 all_9_99
private theorem all_10_50 : block verify 10 51200 = true := joinChecks all_9_100 all_9_101
private theorem all_10_51 : block verify 10 52224 = true := joinChecks all_9_102 all_9_103
private theorem all_11_24 : block verify 11 49152 = true := joinChecks all_10_48 all_10_49
private theorem all_11_25 : block verify 11 51200 = true := joinChecks all_10_50 all_10_51
theorem all_12_12 : block verify 12 49152 = true := joinChecks all_11_24 all_11_25
end TotientBands
