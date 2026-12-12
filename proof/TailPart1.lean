import TailData
namespace TailData
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option Elab.async false
private theorem ext_8_16 : TotientBands.block verify 8 54097 = true := by decide +kernel
private theorem ext_8_17 : TotientBands.block verify 8 54353 = true := by decide +kernel
private theorem ext_8_18 : TotientBands.block verify 8 54609 = true := by decide +kernel
private theorem ext_8_19 : TotientBands.block verify 8 54865 = true := by decide +kernel
private theorem ext_8_20 : TotientBands.block verify 8 55121 = true := by decide +kernel
private theorem ext_8_21 : TotientBands.block verify 8 55377 = true := by decide +kernel
private theorem ext_8_22 : TotientBands.block verify 8 55633 = true := by decide +kernel
private theorem ext_8_23 : TotientBands.block verify 8 55889 = true := by decide +kernel
private theorem ext_8_24 : TotientBands.block verify 8 56145 = true := by decide +kernel
private theorem ext_8_25 : TotientBands.block verify 8 56401 = true := by decide +kernel
private theorem ext_8_26 : TotientBands.block verify 8 56657 = true := by decide +kernel
private theorem ext_8_27 : TotientBands.block verify 8 56913 = true := by decide +kernel
private theorem ext_8_28 : TotientBands.block verify 8 57169 = true := by decide +kernel
private theorem ext_8_29 : TotientBands.block verify 8 57425 = true := by decide +kernel
private theorem ext_8_30 : TotientBands.block verify 8 57681 = true := by decide +kernel
private theorem ext_8_31 : TotientBands.block verify 8 57937 = true := by decide +kernel
private theorem ext_9_8 : TotientBands.block verify 9 54097 = true := TotientBands.joinChecks ext_8_16 ext_8_17
private theorem ext_9_9 : TotientBands.block verify 9 54609 = true := TotientBands.joinChecks ext_8_18 ext_8_19
private theorem ext_9_10 : TotientBands.block verify 9 55121 = true := TotientBands.joinChecks ext_8_20 ext_8_21
private theorem ext_9_11 : TotientBands.block verify 9 55633 = true := TotientBands.joinChecks ext_8_22 ext_8_23
private theorem ext_9_12 : TotientBands.block verify 9 56145 = true := TotientBands.joinChecks ext_8_24 ext_8_25
private theorem ext_9_13 : TotientBands.block verify 9 56657 = true := TotientBands.joinChecks ext_8_26 ext_8_27
private theorem ext_9_14 : TotientBands.block verify 9 57169 = true := TotientBands.joinChecks ext_8_28 ext_8_29
private theorem ext_9_15 : TotientBands.block verify 9 57681 = true := TotientBands.joinChecks ext_8_30 ext_8_31
private theorem ext_10_4 : TotientBands.block verify 10 54097 = true := TotientBands.joinChecks ext_9_8 ext_9_9
private theorem ext_10_5 : TotientBands.block verify 10 55121 = true := TotientBands.joinChecks ext_9_10 ext_9_11
private theorem ext_10_6 : TotientBands.block verify 10 56145 = true := TotientBands.joinChecks ext_9_12 ext_9_13
private theorem ext_10_7 : TotientBands.block verify 10 57169 = true := TotientBands.joinChecks ext_9_14 ext_9_15
private theorem ext_11_2 : TotientBands.block verify 11 54097 = true := TotientBands.joinChecks ext_10_4 ext_10_5
private theorem ext_11_3 : TotientBands.block verify 11 56145 = true := TotientBands.joinChecks ext_10_6 ext_10_7
theorem ext_12_1 : TotientBands.block verify 12 54097 = true := TotientBands.joinChecks ext_11_2 ext_11_3
end TailData
