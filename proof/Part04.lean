import BandData
namespace TotientBands
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option Elab.async false
private theorem all_8_64 : block verify 8 16384 = true := by decide +kernel
private theorem all_8_65 : block verify 8 16640 = true := by decide +kernel
private theorem all_8_66 : block verify 8 16896 = true := by decide +kernel
private theorem all_8_67 : block verify 8 17152 = true := by decide +kernel
private theorem all_8_68 : block verify 8 17408 = true := by decide +kernel
private theorem all_8_69 : block verify 8 17664 = true := by decide +kernel
private theorem all_8_70 : block verify 8 17920 = true := by decide +kernel
private theorem all_8_71 : block verify 8 18176 = true := by decide +kernel
private theorem all_8_72 : block verify 8 18432 = true := by decide +kernel
private theorem all_8_73 : block verify 8 18688 = true := by decide +kernel
private theorem all_8_74 : block verify 8 18944 = true := by decide +kernel
private theorem all_8_75 : block verify 8 19200 = true := by decide +kernel
private theorem all_8_76 : block verify 8 19456 = true := by decide +kernel
private theorem all_8_77 : block verify 8 19712 = true := by decide +kernel
private theorem all_8_78 : block verify 8 19968 = true := by decide +kernel
private theorem all_8_79 : block verify 8 20224 = true := by decide +kernel
private theorem all_9_32 : block verify 9 16384 = true := joinChecks all_8_64 all_8_65
private theorem all_9_33 : block verify 9 16896 = true := joinChecks all_8_66 all_8_67
private theorem all_9_34 : block verify 9 17408 = true := joinChecks all_8_68 all_8_69
private theorem all_9_35 : block verify 9 17920 = true := joinChecks all_8_70 all_8_71
private theorem all_9_36 : block verify 9 18432 = true := joinChecks all_8_72 all_8_73
private theorem all_9_37 : block verify 9 18944 = true := joinChecks all_8_74 all_8_75
private theorem all_9_38 : block verify 9 19456 = true := joinChecks all_8_76 all_8_77
private theorem all_9_39 : block verify 9 19968 = true := joinChecks all_8_78 all_8_79
private theorem all_10_16 : block verify 10 16384 = true := joinChecks all_9_32 all_9_33
private theorem all_10_17 : block verify 10 17408 = true := joinChecks all_9_34 all_9_35
private theorem all_10_18 : block verify 10 18432 = true := joinChecks all_9_36 all_9_37
private theorem all_10_19 : block verify 10 19456 = true := joinChecks all_9_38 all_9_39
private theorem all_11_8 : block verify 11 16384 = true := joinChecks all_10_16 all_10_17
private theorem all_11_9 : block verify 11 18432 = true := joinChecks all_10_18 all_10_19
theorem all_12_4 : block verify 12 16384 = true := joinChecks all_11_8 all_11_9
end TotientBands
