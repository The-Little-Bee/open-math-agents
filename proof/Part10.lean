import BandData
namespace TotientBands
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option Elab.async false
private theorem all_8_160 : block verify 8 40960 = true := by decide +kernel
private theorem all_8_161 : block verify 8 41216 = true := by decide +kernel
private theorem all_8_162 : block verify 8 41472 = true := by decide +kernel
private theorem all_8_163 : block verify 8 41728 = true := by decide +kernel
private theorem all_8_164 : block verify 8 41984 = true := by decide +kernel
private theorem all_8_165 : block verify 8 42240 = true := by decide +kernel
private theorem all_8_166 : block verify 8 42496 = true := by decide +kernel
private theorem all_8_167 : block verify 8 42752 = true := by decide +kernel
private theorem all_8_168 : block verify 8 43008 = true := by decide +kernel
private theorem all_8_169 : block verify 8 43264 = true := by decide +kernel
private theorem all_8_170 : block verify 8 43520 = true := by decide +kernel
private theorem all_8_171 : block verify 8 43776 = true := by decide +kernel
private theorem all_8_172 : block verify 8 44032 = true := by decide +kernel
private theorem all_8_173 : block verify 8 44288 = true := by decide +kernel
private theorem all_8_174 : block verify 8 44544 = true := by decide +kernel
private theorem all_8_175 : block verify 8 44800 = true := by decide +kernel
private theorem all_9_80 : block verify 9 40960 = true := joinChecks all_8_160 all_8_161
private theorem all_9_81 : block verify 9 41472 = true := joinChecks all_8_162 all_8_163
private theorem all_9_82 : block verify 9 41984 = true := joinChecks all_8_164 all_8_165
private theorem all_9_83 : block verify 9 42496 = true := joinChecks all_8_166 all_8_167
private theorem all_9_84 : block verify 9 43008 = true := joinChecks all_8_168 all_8_169
private theorem all_9_85 : block verify 9 43520 = true := joinChecks all_8_170 all_8_171
private theorem all_9_86 : block verify 9 44032 = true := joinChecks all_8_172 all_8_173
private theorem all_9_87 : block verify 9 44544 = true := joinChecks all_8_174 all_8_175
private theorem all_10_40 : block verify 10 40960 = true := joinChecks all_9_80 all_9_81
private theorem all_10_41 : block verify 10 41984 = true := joinChecks all_9_82 all_9_83
private theorem all_10_42 : block verify 10 43008 = true := joinChecks all_9_84 all_9_85
private theorem all_10_43 : block verify 10 44032 = true := joinChecks all_9_86 all_9_87
private theorem all_11_20 : block verify 11 40960 = true := joinChecks all_10_40 all_10_41
private theorem all_11_21 : block verify 11 43008 = true := joinChecks all_10_42 all_10_43
theorem all_12_10 : block verify 12 40960 = true := joinChecks all_11_20 all_11_21
end TotientBands
