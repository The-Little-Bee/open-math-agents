import TailData
namespace TailData
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option Elab.async false
private theorem ext_8_48 : TotientBands.block verify 8 62289 = true := by decide +kernel
private theorem ext_8_49 : TotientBands.block verify 8 62545 = true := by decide +kernel
private theorem ext_8_50 : TotientBands.block verify 8 62801 = true := by decide +kernel
private theorem ext_8_51 : TotientBands.block verify 8 63057 = true := by decide +kernel
private theorem ext_8_52 : TotientBands.block verify 8 63313 = true := by decide +kernel
private theorem ext_8_53 : TotientBands.block verify 8 63569 = true := by decide +kernel
private theorem ext_8_54 : TotientBands.block verify 8 63825 = true := by decide +kernel
private theorem ext_8_55 : TotientBands.block verify 8 64081 = true := by decide +kernel
private theorem ext_8_56 : TotientBands.block verify 8 64337 = true := by decide +kernel
private theorem ext_8_57 : TotientBands.block verify 8 64593 = true := by decide +kernel
private theorem ext_8_58 : TotientBands.block verify 8 64849 = true := by decide +kernel
private theorem ext_8_59 : TotientBands.block verify 8 65105 = true := by decide +kernel
private theorem ext_8_60 : TotientBands.block verify 8 65361 = true := by decide +kernel
private theorem ext_8_61 : TotientBands.block verify 8 65617 = true := by decide +kernel
private theorem ext_8_62 : TotientBands.block verify 8 65873 = true := by decide +kernel
private theorem ext_8_63 : TotientBands.block verify 8 66129 = true := by decide +kernel
private theorem ext_9_24 : TotientBands.block verify 9 62289 = true := TotientBands.joinChecks ext_8_48 ext_8_49
private theorem ext_9_25 : TotientBands.block verify 9 62801 = true := TotientBands.joinChecks ext_8_50 ext_8_51
private theorem ext_9_26 : TotientBands.block verify 9 63313 = true := TotientBands.joinChecks ext_8_52 ext_8_53
private theorem ext_9_27 : TotientBands.block verify 9 63825 = true := TotientBands.joinChecks ext_8_54 ext_8_55
private theorem ext_9_28 : TotientBands.block verify 9 64337 = true := TotientBands.joinChecks ext_8_56 ext_8_57
private theorem ext_9_29 : TotientBands.block verify 9 64849 = true := TotientBands.joinChecks ext_8_58 ext_8_59
private theorem ext_9_30 : TotientBands.block verify 9 65361 = true := TotientBands.joinChecks ext_8_60 ext_8_61
private theorem ext_9_31 : TotientBands.block verify 9 65873 = true := TotientBands.joinChecks ext_8_62 ext_8_63
private theorem ext_10_12 : TotientBands.block verify 10 62289 = true := TotientBands.joinChecks ext_9_24 ext_9_25
private theorem ext_10_13 : TotientBands.block verify 10 63313 = true := TotientBands.joinChecks ext_9_26 ext_9_27
private theorem ext_10_14 : TotientBands.block verify 10 64337 = true := TotientBands.joinChecks ext_9_28 ext_9_29
private theorem ext_10_15 : TotientBands.block verify 10 65361 = true := TotientBands.joinChecks ext_9_30 ext_9_31
private theorem ext_11_6 : TotientBands.block verify 11 62289 = true := TotientBands.joinChecks ext_10_12 ext_10_13
private theorem ext_11_7 : TotientBands.block verify 11 64337 = true := TotientBands.joinChecks ext_10_14 ext_10_15
theorem ext_12_3 : TotientBands.block verify 12 62289 = true := TotientBands.joinChecks ext_11_6 ext_11_7
end TailData
