import BandData
namespace TotientBands
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option Elab.async false
private theorem all_8_208 : block verify 8 53248 = true := by decide +kernel
private theorem all_8_209 : block verify 8 53504 = true := by decide +kernel
private theorem all_8_210 : block verify 8 53760 = true := by decide +kernel
private theorem all_8_211 : block verify 8 54016 = true := by decide +kernel
private theorem all_8_212 : block verify 8 54272 = true := by decide +kernel
private theorem all_8_213 : block verify 8 54528 = true := by decide +kernel
private theorem all_8_214 : block verify 8 54784 = true := by decide +kernel
private theorem all_8_215 : block verify 8 55040 = true := by decide +kernel
private theorem all_8_216 : block verify 8 55296 = true := by decide +kernel
private theorem all_8_217 : block verify 8 55552 = true := by decide +kernel
private theorem all_8_218 : block verify 8 55808 = true := by decide +kernel
private theorem all_8_219 : block verify 8 56064 = true := by decide +kernel
private theorem all_8_220 : block verify 8 56320 = true := by decide +kernel
private theorem all_8_221 : block verify 8 56576 = true := by decide +kernel
private theorem all_8_222 : block verify 8 56832 = true := by decide +kernel
private theorem all_8_223 : block verify 8 57088 = true := by decide +kernel
private theorem all_9_104 : block verify 9 53248 = true := joinChecks all_8_208 all_8_209
private theorem all_9_105 : block verify 9 53760 = true := joinChecks all_8_210 all_8_211
private theorem all_9_106 : block verify 9 54272 = true := joinChecks all_8_212 all_8_213
private theorem all_9_107 : block verify 9 54784 = true := joinChecks all_8_214 all_8_215
private theorem all_9_108 : block verify 9 55296 = true := joinChecks all_8_216 all_8_217
private theorem all_9_109 : block verify 9 55808 = true := joinChecks all_8_218 all_8_219
private theorem all_9_110 : block verify 9 56320 = true := joinChecks all_8_220 all_8_221
private theorem all_9_111 : block verify 9 56832 = true := joinChecks all_8_222 all_8_223
private theorem all_10_52 : block verify 10 53248 = true := joinChecks all_9_104 all_9_105
private theorem all_10_53 : block verify 10 54272 = true := joinChecks all_9_106 all_9_107
private theorem all_10_54 : block verify 10 55296 = true := joinChecks all_9_108 all_9_109
private theorem all_10_55 : block verify 10 56320 = true := joinChecks all_9_110 all_9_111
private theorem all_11_26 : block verify 11 53248 = true := joinChecks all_10_52 all_10_53
private theorem all_11_27 : block verify 11 55296 = true := joinChecks all_10_54 all_10_55
theorem all_12_13 : block verify 12 53248 = true := joinChecks all_11_26 all_11_27
end TotientBands
