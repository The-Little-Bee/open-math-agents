import BandData
namespace TotientBands
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option Elab.async false
private theorem all_8_16 : block verify 8 4096 = true := by decide +kernel
private theorem all_8_17 : block verify 8 4352 = true := by decide +kernel
private theorem all_8_18 : block verify 8 4608 = true := by decide +kernel
private theorem all_8_19 : block verify 8 4864 = true := by decide +kernel
private theorem all_8_20 : block verify 8 5120 = true := by decide +kernel
private theorem all_8_21 : block verify 8 5376 = true := by decide +kernel
private theorem all_8_22 : block verify 8 5632 = true := by decide +kernel
private theorem all_8_23 : block verify 8 5888 = true := by decide +kernel
private theorem all_8_24 : block verify 8 6144 = true := by decide +kernel
private theorem all_8_25 : block verify 8 6400 = true := by decide +kernel
private theorem all_8_26 : block verify 8 6656 = true := by decide +kernel
private theorem all_8_27 : block verify 8 6912 = true := by decide +kernel
private theorem all_8_28 : block verify 8 7168 = true := by decide +kernel
private theorem all_8_29 : block verify 8 7424 = true := by decide +kernel
private theorem all_8_30 : block verify 8 7680 = true := by decide +kernel
private theorem all_8_31 : block verify 8 7936 = true := by decide +kernel
private theorem all_9_8 : block verify 9 4096 = true := joinChecks all_8_16 all_8_17
private theorem all_9_9 : block verify 9 4608 = true := joinChecks all_8_18 all_8_19
private theorem all_9_10 : block verify 9 5120 = true := joinChecks all_8_20 all_8_21
private theorem all_9_11 : block verify 9 5632 = true := joinChecks all_8_22 all_8_23
private theorem all_9_12 : block verify 9 6144 = true := joinChecks all_8_24 all_8_25
private theorem all_9_13 : block verify 9 6656 = true := joinChecks all_8_26 all_8_27
private theorem all_9_14 : block verify 9 7168 = true := joinChecks all_8_28 all_8_29
private theorem all_9_15 : block verify 9 7680 = true := joinChecks all_8_30 all_8_31
private theorem all_10_4 : block verify 10 4096 = true := joinChecks all_9_8 all_9_9
private theorem all_10_5 : block verify 10 5120 = true := joinChecks all_9_10 all_9_11
private theorem all_10_6 : block verify 10 6144 = true := joinChecks all_9_12 all_9_13
private theorem all_10_7 : block verify 10 7168 = true := joinChecks all_9_14 all_9_15
private theorem all_11_2 : block verify 11 4096 = true := joinChecks all_10_4 all_10_5
private theorem all_11_3 : block verify 11 6144 = true := joinChecks all_10_6 all_10_7
theorem all_12_1 : block verify 12 4096 = true := joinChecks all_11_2 all_11_3
end TotientBands
