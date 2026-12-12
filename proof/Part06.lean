import BandData
namespace TotientBands
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option Elab.async false
private theorem all_8_96 : block verify 8 24576 = true := by decide +kernel
private theorem all_8_97 : block verify 8 24832 = true := by decide +kernel
private theorem all_8_98 : block verify 8 25088 = true := by decide +kernel
private theorem all_8_99 : block verify 8 25344 = true := by decide +kernel
private theorem all_8_100 : block verify 8 25600 = true := by decide +kernel
private theorem all_8_101 : block verify 8 25856 = true := by decide +kernel
private theorem all_8_102 : block verify 8 26112 = true := by decide +kernel
private theorem all_8_103 : block verify 8 26368 = true := by decide +kernel
private theorem all_8_104 : block verify 8 26624 = true := by decide +kernel
private theorem all_8_105 : block verify 8 26880 = true := by decide +kernel
private theorem all_8_106 : block verify 8 27136 = true := by decide +kernel
private theorem all_8_107 : block verify 8 27392 = true := by decide +kernel
private theorem all_8_108 : block verify 8 27648 = true := by decide +kernel
private theorem all_8_109 : block verify 8 27904 = true := by decide +kernel
private theorem all_8_110 : block verify 8 28160 = true := by decide +kernel
private theorem all_8_111 : block verify 8 28416 = true := by decide +kernel
private theorem all_9_48 : block verify 9 24576 = true := joinChecks all_8_96 all_8_97
private theorem all_9_49 : block verify 9 25088 = true := joinChecks all_8_98 all_8_99
private theorem all_9_50 : block verify 9 25600 = true := joinChecks all_8_100 all_8_101
private theorem all_9_51 : block verify 9 26112 = true := joinChecks all_8_102 all_8_103
private theorem all_9_52 : block verify 9 26624 = true := joinChecks all_8_104 all_8_105
private theorem all_9_53 : block verify 9 27136 = true := joinChecks all_8_106 all_8_107
private theorem all_9_54 : block verify 9 27648 = true := joinChecks all_8_108 all_8_109
private theorem all_9_55 : block verify 9 28160 = true := joinChecks all_8_110 all_8_111
private theorem all_10_24 : block verify 10 24576 = true := joinChecks all_9_48 all_9_49
private theorem all_10_25 : block verify 10 25600 = true := joinChecks all_9_50 all_9_51
private theorem all_10_26 : block verify 10 26624 = true := joinChecks all_9_52 all_9_53
private theorem all_10_27 : block verify 10 27648 = true := joinChecks all_9_54 all_9_55
private theorem all_11_12 : block verify 11 24576 = true := joinChecks all_10_24 all_10_25
private theorem all_11_13 : block verify 11 26624 = true := joinChecks all_10_26 all_10_27
theorem all_12_6 : block verify 12 24576 = true := joinChecks all_11_12 all_11_13
end TotientBands
