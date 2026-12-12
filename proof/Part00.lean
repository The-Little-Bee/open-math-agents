import BandData
namespace TotientBands
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option Elab.async false
private theorem all_8_0 : block verify 8 0 = true := by decide +kernel
private theorem all_8_1 : block verify 8 256 = true := by decide +kernel
private theorem all_8_2 : block verify 8 512 = true := by decide +kernel
private theorem all_8_3 : block verify 8 768 = true := by decide +kernel
private theorem all_8_4 : block verify 8 1024 = true := by decide +kernel
private theorem all_8_5 : block verify 8 1280 = true := by decide +kernel
private theorem all_8_6 : block verify 8 1536 = true := by decide +kernel
private theorem all_8_7 : block verify 8 1792 = true := by decide +kernel
private theorem all_8_8 : block verify 8 2048 = true := by decide +kernel
private theorem all_8_9 : block verify 8 2304 = true := by decide +kernel
private theorem all_8_10 : block verify 8 2560 = true := by decide +kernel
private theorem all_8_11 : block verify 8 2816 = true := by decide +kernel
private theorem all_8_12 : block verify 8 3072 = true := by decide +kernel
private theorem all_8_13 : block verify 8 3328 = true := by decide +kernel
private theorem all_8_14 : block verify 8 3584 = true := by decide +kernel
private theorem all_8_15 : block verify 8 3840 = true := by decide +kernel
private theorem all_9_0 : block verify 9 0 = true := joinChecks all_8_0 all_8_1
private theorem all_9_1 : block verify 9 512 = true := joinChecks all_8_2 all_8_3
private theorem all_9_2 : block verify 9 1024 = true := joinChecks all_8_4 all_8_5
private theorem all_9_3 : block verify 9 1536 = true := joinChecks all_8_6 all_8_7
private theorem all_9_4 : block verify 9 2048 = true := joinChecks all_8_8 all_8_9
private theorem all_9_5 : block verify 9 2560 = true := joinChecks all_8_10 all_8_11
private theorem all_9_6 : block verify 9 3072 = true := joinChecks all_8_12 all_8_13
private theorem all_9_7 : block verify 9 3584 = true := joinChecks all_8_14 all_8_15
private theorem all_10_0 : block verify 10 0 = true := joinChecks all_9_0 all_9_1
private theorem all_10_1 : block verify 10 1024 = true := joinChecks all_9_2 all_9_3
private theorem all_10_2 : block verify 10 2048 = true := joinChecks all_9_4 all_9_5
private theorem all_10_3 : block verify 10 3072 = true := joinChecks all_9_6 all_9_7
private theorem all_11_0 : block verify 11 0 = true := joinChecks all_10_0 all_10_1
private theorem all_11_1 : block verify 11 2048 = true := joinChecks all_10_2 all_10_3
theorem all_12_0 : block verify 12 0 = true := joinChecks all_11_0 all_11_1
end TotientBands
