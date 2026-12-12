import BandData
namespace TotientBands
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option Elab.async false
private theorem all_8_240 : block verify 8 61440 = true := by decide +kernel
private theorem all_8_241 : block verify 8 61696 = true := by decide +kernel
private theorem all_8_242 : block verify 8 61952 = true := by decide +kernel
private theorem all_8_243 : block verify 8 62208 = true := by decide +kernel
private theorem all_8_244 : block verify 8 62464 = true := by decide +kernel
private theorem all_8_245 : block verify 8 62720 = true := by decide +kernel
private theorem all_8_246 : block verify 8 62976 = true := by decide +kernel
private theorem all_8_247 : block verify 8 63232 = true := by decide +kernel
private theorem all_8_248 : block verify 8 63488 = true := by decide +kernel
private theorem all_8_249 : block verify 8 63744 = true := by decide +kernel
private theorem all_8_250 : block verify 8 64000 = true := by decide +kernel
private theorem all_8_251 : block verify 8 64256 = true := by decide +kernel
private theorem all_8_252 : block verify 8 64512 = true := by decide +kernel
private theorem all_8_253 : block verify 8 64768 = true := by decide +kernel
private theorem all_8_254 : block verify 8 65024 = true := by decide +kernel
private theorem all_8_255 : block verify 8 65280 = true := by decide +kernel
private theorem all_9_120 : block verify 9 61440 = true := joinChecks all_8_240 all_8_241
private theorem all_9_121 : block verify 9 61952 = true := joinChecks all_8_242 all_8_243
private theorem all_9_122 : block verify 9 62464 = true := joinChecks all_8_244 all_8_245
private theorem all_9_123 : block verify 9 62976 = true := joinChecks all_8_246 all_8_247
private theorem all_9_124 : block verify 9 63488 = true := joinChecks all_8_248 all_8_249
private theorem all_9_125 : block verify 9 64000 = true := joinChecks all_8_250 all_8_251
private theorem all_9_126 : block verify 9 64512 = true := joinChecks all_8_252 all_8_253
private theorem all_9_127 : block verify 9 65024 = true := joinChecks all_8_254 all_8_255
private theorem all_10_60 : block verify 10 61440 = true := joinChecks all_9_120 all_9_121
private theorem all_10_61 : block verify 10 62464 = true := joinChecks all_9_122 all_9_123
private theorem all_10_62 : block verify 10 63488 = true := joinChecks all_9_124 all_9_125
private theorem all_10_63 : block verify 10 64512 = true := joinChecks all_9_126 all_9_127
private theorem all_11_30 : block verify 11 61440 = true := joinChecks all_10_60 all_10_61
private theorem all_11_31 : block verify 11 63488 = true := joinChecks all_10_62 all_10_63
theorem all_12_15 : block verify 12 61440 = true := joinChecks all_11_30 all_11_31
end TotientBands
