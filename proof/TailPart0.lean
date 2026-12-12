import TailData
namespace TailData
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option Elab.async false
private theorem ext_8_0 : TotientBands.block verify 8 50001 = true := by decide +kernel
private theorem ext_8_1 : TotientBands.block verify 8 50257 = true := by decide +kernel
private theorem ext_8_2 : TotientBands.block verify 8 50513 = true := by decide +kernel
private theorem ext_8_3 : TotientBands.block verify 8 50769 = true := by decide +kernel
private theorem ext_8_4 : TotientBands.block verify 8 51025 = true := by decide +kernel
private theorem ext_8_5 : TotientBands.block verify 8 51281 = true := by decide +kernel
private theorem ext_8_6 : TotientBands.block verify 8 51537 = true := by decide +kernel
private theorem ext_8_7 : TotientBands.block verify 8 51793 = true := by decide +kernel
private theorem ext_8_8 : TotientBands.block verify 8 52049 = true := by decide +kernel
private theorem ext_8_9 : TotientBands.block verify 8 52305 = true := by decide +kernel
private theorem ext_8_10 : TotientBands.block verify 8 52561 = true := by decide +kernel
private theorem ext_8_11 : TotientBands.block verify 8 52817 = true := by decide +kernel
private theorem ext_8_12 : TotientBands.block verify 8 53073 = true := by decide +kernel
private theorem ext_8_13 : TotientBands.block verify 8 53329 = true := by decide +kernel
private theorem ext_8_14 : TotientBands.block verify 8 53585 = true := by decide +kernel
private theorem ext_8_15 : TotientBands.block verify 8 53841 = true := by decide +kernel
private theorem ext_9_0 : TotientBands.block verify 9 50001 = true := TotientBands.joinChecks ext_8_0 ext_8_1
private theorem ext_9_1 : TotientBands.block verify 9 50513 = true := TotientBands.joinChecks ext_8_2 ext_8_3
private theorem ext_9_2 : TotientBands.block verify 9 51025 = true := TotientBands.joinChecks ext_8_4 ext_8_5
private theorem ext_9_3 : TotientBands.block verify 9 51537 = true := TotientBands.joinChecks ext_8_6 ext_8_7
private theorem ext_9_4 : TotientBands.block verify 9 52049 = true := TotientBands.joinChecks ext_8_8 ext_8_9
private theorem ext_9_5 : TotientBands.block verify 9 52561 = true := TotientBands.joinChecks ext_8_10 ext_8_11
private theorem ext_9_6 : TotientBands.block verify 9 53073 = true := TotientBands.joinChecks ext_8_12 ext_8_13
private theorem ext_9_7 : TotientBands.block verify 9 53585 = true := TotientBands.joinChecks ext_8_14 ext_8_15
private theorem ext_10_0 : TotientBands.block verify 10 50001 = true := TotientBands.joinChecks ext_9_0 ext_9_1
private theorem ext_10_1 : TotientBands.block verify 10 51025 = true := TotientBands.joinChecks ext_9_2 ext_9_3
private theorem ext_10_2 : TotientBands.block verify 10 52049 = true := TotientBands.joinChecks ext_9_4 ext_9_5
private theorem ext_10_3 : TotientBands.block verify 10 53073 = true := TotientBands.joinChecks ext_9_6 ext_9_7
private theorem ext_11_0 : TotientBands.block verify 11 50001 = true := TotientBands.joinChecks ext_10_0 ext_10_1
private theorem ext_11_1 : TotientBands.block verify 11 52049 = true := TotientBands.joinChecks ext_10_2 ext_10_3
theorem ext_12_0 : TotientBands.block verify 12 50001 = true := TotientBands.joinChecks ext_11_0 ext_11_1
end TailData
