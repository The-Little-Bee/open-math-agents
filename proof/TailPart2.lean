import TailData
namespace TailData
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option Elab.async false
private theorem ext_8_32 : TotientBands.block verify 8 58193 = true := by decide +kernel
private theorem ext_8_33 : TotientBands.block verify 8 58449 = true := by decide +kernel
private theorem ext_8_34 : TotientBands.block verify 8 58705 = true := by decide +kernel
private theorem ext_8_35 : TotientBands.block verify 8 58961 = true := by decide +kernel
private theorem ext_8_36 : TotientBands.block verify 8 59217 = true := by decide +kernel
private theorem ext_8_37 : TotientBands.block verify 8 59473 = true := by decide +kernel
private theorem ext_8_38 : TotientBands.block verify 8 59729 = true := by decide +kernel
private theorem ext_8_39 : TotientBands.block verify 8 59985 = true := by decide +kernel
private theorem ext_8_40 : TotientBands.block verify 8 60241 = true := by decide +kernel
private theorem ext_8_41 : TotientBands.block verify 8 60497 = true := by decide +kernel
private theorem ext_8_42 : TotientBands.block verify 8 60753 = true := by decide +kernel
private theorem ext_8_43 : TotientBands.block verify 8 61009 = true := by decide +kernel
private theorem ext_8_44 : TotientBands.block verify 8 61265 = true := by decide +kernel
private theorem ext_8_45 : TotientBands.block verify 8 61521 = true := by decide +kernel
private theorem ext_8_46 : TotientBands.block verify 8 61777 = true := by decide +kernel
private theorem ext_8_47 : TotientBands.block verify 8 62033 = true := by decide +kernel
private theorem ext_9_16 : TotientBands.block verify 9 58193 = true := TotientBands.joinChecks ext_8_32 ext_8_33
private theorem ext_9_17 : TotientBands.block verify 9 58705 = true := TotientBands.joinChecks ext_8_34 ext_8_35
private theorem ext_9_18 : TotientBands.block verify 9 59217 = true := TotientBands.joinChecks ext_8_36 ext_8_37
private theorem ext_9_19 : TotientBands.block verify 9 59729 = true := TotientBands.joinChecks ext_8_38 ext_8_39
private theorem ext_9_20 : TotientBands.block verify 9 60241 = true := TotientBands.joinChecks ext_8_40 ext_8_41
private theorem ext_9_21 : TotientBands.block verify 9 60753 = true := TotientBands.joinChecks ext_8_42 ext_8_43
private theorem ext_9_22 : TotientBands.block verify 9 61265 = true := TotientBands.joinChecks ext_8_44 ext_8_45
private theorem ext_9_23 : TotientBands.block verify 9 61777 = true := TotientBands.joinChecks ext_8_46 ext_8_47
private theorem ext_10_8 : TotientBands.block verify 10 58193 = true := TotientBands.joinChecks ext_9_16 ext_9_17
private theorem ext_10_9 : TotientBands.block verify 10 59217 = true := TotientBands.joinChecks ext_9_18 ext_9_19
private theorem ext_10_10 : TotientBands.block verify 10 60241 = true := TotientBands.joinChecks ext_9_20 ext_9_21
private theorem ext_10_11 : TotientBands.block verify 10 61265 = true := TotientBands.joinChecks ext_9_22 ext_9_23
private theorem ext_11_4 : TotientBands.block verify 11 58193 = true := TotientBands.joinChecks ext_10_8 ext_10_9
private theorem ext_11_5 : TotientBands.block verify 11 60241 = true := TotientBands.joinChecks ext_10_10 ext_10_11
theorem ext_12_2 : TotientBands.block verify 12 58193 = true := TotientBands.joinChecks ext_11_4 ext_11_5
end TailData
