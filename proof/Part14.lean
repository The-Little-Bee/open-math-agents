import BandData
namespace TotientBands
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option Elab.async false
private theorem all_8_224 : block verify 8 57344 = true := by decide +kernel
private theorem all_8_225 : block verify 8 57600 = true := by decide +kernel
private theorem all_8_226 : block verify 8 57856 = true := by decide +kernel
private theorem all_8_227 : block verify 8 58112 = true := by decide +kernel
private theorem all_8_228 : block verify 8 58368 = true := by decide +kernel
private theorem all_8_229 : block verify 8 58624 = true := by decide +kernel
private theorem all_8_230 : block verify 8 58880 = true := by decide +kernel
private theorem all_8_231 : block verify 8 59136 = true := by decide +kernel
private theorem all_8_232 : block verify 8 59392 = true := by decide +kernel
private theorem all_8_233 : block verify 8 59648 = true := by decide +kernel
private theorem all_8_234 : block verify 8 59904 = true := by decide +kernel
private theorem all_8_235 : block verify 8 60160 = true := by decide +kernel
private theorem all_8_236 : block verify 8 60416 = true := by decide +kernel
private theorem all_8_237 : block verify 8 60672 = true := by decide +kernel
private theorem all_8_238 : block verify 8 60928 = true := by decide +kernel
private theorem all_8_239 : block verify 8 61184 = true := by decide +kernel
private theorem all_9_112 : block verify 9 57344 = true := joinChecks all_8_224 all_8_225
private theorem all_9_113 : block verify 9 57856 = true := joinChecks all_8_226 all_8_227
private theorem all_9_114 : block verify 9 58368 = true := joinChecks all_8_228 all_8_229
private theorem all_9_115 : block verify 9 58880 = true := joinChecks all_8_230 all_8_231
private theorem all_9_116 : block verify 9 59392 = true := joinChecks all_8_232 all_8_233
private theorem all_9_117 : block verify 9 59904 = true := joinChecks all_8_234 all_8_235
private theorem all_9_118 : block verify 9 60416 = true := joinChecks all_8_236 all_8_237
private theorem all_9_119 : block verify 9 60928 = true := joinChecks all_8_238 all_8_239
private theorem all_10_56 : block verify 10 57344 = true := joinChecks all_9_112 all_9_113
private theorem all_10_57 : block verify 10 58368 = true := joinChecks all_9_114 all_9_115
private theorem all_10_58 : block verify 10 59392 = true := joinChecks all_9_116 all_9_117
private theorem all_10_59 : block verify 10 60416 = true := joinChecks all_9_118 all_9_119
private theorem all_11_28 : block verify 11 57344 = true := joinChecks all_10_56 all_10_57
private theorem all_11_29 : block verify 11 59392 = true := joinChecks all_10_58 all_10_59
theorem all_12_14 : block verify 12 57344 = true := joinChecks all_11_28 all_11_29
end TotientBands
