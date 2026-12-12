import BandData
namespace TotientBands
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option Elab.async false
private theorem all_8_32 : block verify 8 8192 = true := by decide +kernel
private theorem all_8_33 : block verify 8 8448 = true := by decide +kernel
private theorem all_8_34 : block verify 8 8704 = true := by decide +kernel
private theorem all_8_35 : block verify 8 8960 = true := by decide +kernel
private theorem all_8_36 : block verify 8 9216 = true := by decide +kernel
private theorem all_8_37 : block verify 8 9472 = true := by decide +kernel
private theorem all_8_38 : block verify 8 9728 = true := by decide +kernel
private theorem all_8_39 : block verify 8 9984 = true := by decide +kernel
private theorem all_8_40 : block verify 8 10240 = true := by decide +kernel
private theorem all_8_41 : block verify 8 10496 = true := by decide +kernel
private theorem all_8_42 : block verify 8 10752 = true := by decide +kernel
private theorem all_8_43 : block verify 8 11008 = true := by decide +kernel
private theorem all_8_44 : block verify 8 11264 = true := by decide +kernel
private theorem all_8_45 : block verify 8 11520 = true := by decide +kernel
private theorem all_8_46 : block verify 8 11776 = true := by decide +kernel
private theorem all_8_47 : block verify 8 12032 = true := by decide +kernel
private theorem all_9_16 : block verify 9 8192 = true := joinChecks all_8_32 all_8_33
private theorem all_9_17 : block verify 9 8704 = true := joinChecks all_8_34 all_8_35
private theorem all_9_18 : block verify 9 9216 = true := joinChecks all_8_36 all_8_37
private theorem all_9_19 : block verify 9 9728 = true := joinChecks all_8_38 all_8_39
private theorem all_9_20 : block verify 9 10240 = true := joinChecks all_8_40 all_8_41
private theorem all_9_21 : block verify 9 10752 = true := joinChecks all_8_42 all_8_43
private theorem all_9_22 : block verify 9 11264 = true := joinChecks all_8_44 all_8_45
private theorem all_9_23 : block verify 9 11776 = true := joinChecks all_8_46 all_8_47
private theorem all_10_8 : block verify 10 8192 = true := joinChecks all_9_16 all_9_17
private theorem all_10_9 : block verify 10 9216 = true := joinChecks all_9_18 all_9_19
private theorem all_10_10 : block verify 10 10240 = true := joinChecks all_9_20 all_9_21
private theorem all_10_11 : block verify 10 11264 = true := joinChecks all_9_22 all_9_23
private theorem all_11_4 : block verify 11 8192 = true := joinChecks all_10_8 all_10_9
private theorem all_11_5 : block verify 11 10240 = true := joinChecks all_10_10 all_10_11
theorem all_12_2 : block verify 12 8192 = true := joinChecks all_11_4 all_11_5
end TotientBands
