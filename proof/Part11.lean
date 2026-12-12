import BandData
namespace TotientBands
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option Elab.async false
private theorem all_8_176 : block verify 8 45056 = true := by decide +kernel
private theorem all_8_177 : block verify 8 45312 = true := by decide +kernel
private theorem all_8_178 : block verify 8 45568 = true := by decide +kernel
private theorem all_8_179 : block verify 8 45824 = true := by decide +kernel
private theorem all_8_180 : block verify 8 46080 = true := by decide +kernel
private theorem all_8_181 : block verify 8 46336 = true := by decide +kernel
private theorem all_8_182 : block verify 8 46592 = true := by decide +kernel
private theorem all_8_183 : block verify 8 46848 = true := by decide +kernel
private theorem all_8_184 : block verify 8 47104 = true := by decide +kernel
private theorem all_8_185 : block verify 8 47360 = true := by decide +kernel
private theorem all_8_186 : block verify 8 47616 = true := by decide +kernel
private theorem all_8_187 : block verify 8 47872 = true := by decide +kernel
private theorem all_8_188 : block verify 8 48128 = true := by decide +kernel
private theorem all_8_189 : block verify 8 48384 = true := by decide +kernel
private theorem all_8_190 : block verify 8 48640 = true := by decide +kernel
private theorem all_8_191 : block verify 8 48896 = true := by decide +kernel
private theorem all_9_88 : block verify 9 45056 = true := joinChecks all_8_176 all_8_177
private theorem all_9_89 : block verify 9 45568 = true := joinChecks all_8_178 all_8_179
private theorem all_9_90 : block verify 9 46080 = true := joinChecks all_8_180 all_8_181
private theorem all_9_91 : block verify 9 46592 = true := joinChecks all_8_182 all_8_183
private theorem all_9_92 : block verify 9 47104 = true := joinChecks all_8_184 all_8_185
private theorem all_9_93 : block verify 9 47616 = true := joinChecks all_8_186 all_8_187
private theorem all_9_94 : block verify 9 48128 = true := joinChecks all_8_188 all_8_189
private theorem all_9_95 : block verify 9 48640 = true := joinChecks all_8_190 all_8_191
private theorem all_10_44 : block verify 10 45056 = true := joinChecks all_9_88 all_9_89
private theorem all_10_45 : block verify 10 46080 = true := joinChecks all_9_90 all_9_91
private theorem all_10_46 : block verify 10 47104 = true := joinChecks all_9_92 all_9_93
private theorem all_10_47 : block verify 10 48128 = true := joinChecks all_9_94 all_9_95
private theorem all_11_22 : block verify 11 45056 = true := joinChecks all_10_44 all_10_45
private theorem all_11_23 : block verify 11 47104 = true := joinChecks all_10_46 all_10_47
theorem all_12_11 : block verify 12 45056 = true := joinChecks all_11_22 all_11_23
end TotientBands
