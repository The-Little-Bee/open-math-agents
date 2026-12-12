import BandData
namespace TotientBands
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option Elab.async false
private theorem all_8_48 : block verify 8 12288 = true := by decide +kernel
private theorem all_8_49 : block verify 8 12544 = true := by decide +kernel
private theorem all_8_50 : block verify 8 12800 = true := by decide +kernel
private theorem all_8_51 : block verify 8 13056 = true := by decide +kernel
private theorem all_8_52 : block verify 8 13312 = true := by decide +kernel
private theorem all_8_53 : block verify 8 13568 = true := by decide +kernel
private theorem all_8_54 : block verify 8 13824 = true := by decide +kernel
private theorem all_8_55 : block verify 8 14080 = true := by decide +kernel
private theorem all_8_56 : block verify 8 14336 = true := by decide +kernel
private theorem all_8_57 : block verify 8 14592 = true := by decide +kernel
private theorem all_8_58 : block verify 8 14848 = true := by decide +kernel
private theorem all_8_59 : block verify 8 15104 = true := by decide +kernel
private theorem all_8_60 : block verify 8 15360 = true := by decide +kernel
private theorem all_8_61 : block verify 8 15616 = true := by decide +kernel
private theorem all_8_62 : block verify 8 15872 = true := by decide +kernel
private theorem all_8_63 : block verify 8 16128 = true := by decide +kernel
private theorem all_9_24 : block verify 9 12288 = true := joinChecks all_8_48 all_8_49
private theorem all_9_25 : block verify 9 12800 = true := joinChecks all_8_50 all_8_51
private theorem all_9_26 : block verify 9 13312 = true := joinChecks all_8_52 all_8_53
private theorem all_9_27 : block verify 9 13824 = true := joinChecks all_8_54 all_8_55
private theorem all_9_28 : block verify 9 14336 = true := joinChecks all_8_56 all_8_57
private theorem all_9_29 : block verify 9 14848 = true := joinChecks all_8_58 all_8_59
private theorem all_9_30 : block verify 9 15360 = true := joinChecks all_8_60 all_8_61
private theorem all_9_31 : block verify 9 15872 = true := joinChecks all_8_62 all_8_63
private theorem all_10_12 : block verify 10 12288 = true := joinChecks all_9_24 all_9_25
private theorem all_10_13 : block verify 10 13312 = true := joinChecks all_9_26 all_9_27
private theorem all_10_14 : block verify 10 14336 = true := joinChecks all_9_28 all_9_29
private theorem all_10_15 : block verify 10 15360 = true := joinChecks all_9_30 all_9_31
private theorem all_11_6 : block verify 11 12288 = true := joinChecks all_10_12 all_10_13
private theorem all_11_7 : block verify 11 14336 = true := joinChecks all_10_14 all_10_15
theorem all_12_3 : block verify 12 12288 = true := joinChecks all_11_6 all_11_7
end TotientBands
