import Bridge
import Mathlib.Tactic.NormNum.Prime
import Seg20724x1x1
import Seg20724x2x4
import Seg20724x5x8
import Seg20724x9x12
import Seg20724x13x16
import Seg20724x17x20
import Seg20724x21x24
import Seg20724x25x28
import Seg20724x29x32
import Seg20724x33x36
import Seg20724x37x40
import Seg20724x41x44
import Seg20724x45x48
import Seg20724x49x52
import Seg20724x53x56
import Seg20724x57x60
import Seg20724x61x64
import Seg20724x65x68
import Seg20724x69x72
import Seg20724x73x76
import Seg20724x77x80
import Seg20724x81x84
import Seg20724x85x88
import Seg20724x89x92
import Seg20724x93x96
import Seg20724x97x100
import Seg20724x101x105
import Seg20724x106x110
import Seg20724x111x115
import Seg20724x116x120
import Seg20724x121x125
import Seg20724x126x130
import Seg20724x131x135
import Seg20724x136x140
import Seg20724x141x145
import Seg20724x146x150
import Seg20724x151x155
import Seg20724x156x160
import Seg20724x161x165
import Seg20724x166x170
import Seg20724x171x175
import Seg20724x176x180
import Seg20724x181x185
import Seg20724x186x190
import Seg20724x191x195
import Seg20724x196x200
import Seg20724x201x205
import Seg20724x206x210
import Seg20724x211x215
import Seg20724x216x220
import Seg20724x221x225
import Seg20724x226x230
import Seg20724x231x235
import Seg20724x236x240
import Seg20724x241x245
import Seg20724x246x250
import Seg20724x251x255
import Seg20724x256x260
import Seg20724x261x265
import Seg20724x266x270
import Seg20724x271x275
import Seg20724x276x280
import Seg20724x281x285
import Seg20724x286x290
import Seg20724x291x295
import Seg20724x296x300
import Seg20724x301x310
import Seg20724x311x320
import Seg20724x321x330
import Seg20724x331x340
import Seg20724x341x350
import Seg20724x351x360
import Seg20724x361x370
import Seg20724x371x380
import Seg20724x381x390
import Seg20724x391x400
import Seg20724x401x410
import Seg20724x411x420
import Seg20724x421x430
import Seg20724x431x440
import Seg20724x441x450
import Seg20724x451x460
import Seg20724x461x470
import Seg20724x471x480
import Seg20724x481x490
import Seg20724x491x500
import Seg20724x501x520
import Seg20724x521x540
import Seg20724x541x560
import Seg20724x561x580
import Seg20724x581x600
import Seg20724x601x650
import Seg20724x651x700
import Seg20724x701x781
namespace PrimeStep
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 32768
private theorem base_20724 : Nat.Prime 71879933 :=
  @prime_of_check 71879933 49639 21 55458453 28732348 15 (by norm_num) (by decide +kernel)
theorem prime_20724_from_1 : Nat.Prime (2^20724 + 3 : ℕ) := by
  have h701 := part_20724_701_781 Nat.Prime (@prime_of_check) base_20724
  have h651 := part_20724_651_700 Nat.Prime (@prime_of_check) h701
  have h601 := part_20724_601_650 Nat.Prime (@prime_of_check) h651
  have h581 := part_20724_581_600 Nat.Prime (@prime_of_check) h601
  have h561 := part_20724_561_580 Nat.Prime (@prime_of_check) h581
  have h541 := part_20724_541_560 Nat.Prime (@prime_of_check) h561
  have h521 := part_20724_521_540 Nat.Prime (@prime_of_check) h541
  have h501 := part_20724_501_520 Nat.Prime (@prime_of_check) h521
  have h491 := part_20724_491_500 Nat.Prime (@prime_of_check) h501
  have h481 := part_20724_481_490 Nat.Prime (@prime_of_check) h491
  have h471 := part_20724_471_480 Nat.Prime (@prime_of_check) h481
  have h461 := part_20724_461_470 Nat.Prime (@prime_of_check) h471
  have h451 := part_20724_451_460 Nat.Prime (@prime_of_check) h461
  have h441 := part_20724_441_450 Nat.Prime (@prime_of_check) h451
  have h431 := part_20724_431_440 Nat.Prime (@prime_of_check) h441
  have h421 := part_20724_421_430 Nat.Prime (@prime_of_check) h431
  have h411 := part_20724_411_420 Nat.Prime (@prime_of_check) h421
  have h401 := part_20724_401_410 Nat.Prime (@prime_of_check) h411
  have h391 := part_20724_391_400 Nat.Prime (@prime_of_check) h401
  have h381 := part_20724_381_390 Nat.Prime (@prime_of_check) h391
  have h371 := part_20724_371_380 Nat.Prime (@prime_of_check) h381
  have h361 := part_20724_361_370 Nat.Prime (@prime_of_check) h371
  have h351 := part_20724_351_360 Nat.Prime (@prime_of_check) h361
  have h341 := part_20724_341_350 Nat.Prime (@prime_of_check) h351
  have h331 := part_20724_331_340 Nat.Prime (@prime_of_check) h341
  have h321 := part_20724_321_330 Nat.Prime (@prime_of_check) h331
  have h311 := part_20724_311_320 Nat.Prime (@prime_of_check) h321
  have h301 := part_20724_301_310 Nat.Prime (@prime_of_check) h311
  have h296 := part_20724_296_300 Nat.Prime (@prime_of_check) h301
  have h291 := part_20724_291_295 Nat.Prime (@prime_of_check) h296
  have h286 := part_20724_286_290 Nat.Prime (@prime_of_check) h291
  have h281 := part_20724_281_285 Nat.Prime (@prime_of_check) h286
  have h276 := part_20724_276_280 Nat.Prime (@prime_of_check) h281
  have h271 := part_20724_271_275 Nat.Prime (@prime_of_check) h276
  have h266 := part_20724_266_270 Nat.Prime (@prime_of_check) h271
  have h261 := part_20724_261_265 Nat.Prime (@prime_of_check) h266
  have h256 := part_20724_256_260 Nat.Prime (@prime_of_check) h261
  have h251 := part_20724_251_255 Nat.Prime (@prime_of_check) h256
  have h246 := part_20724_246_250 Nat.Prime (@prime_of_check) h251
  have h241 := part_20724_241_245 Nat.Prime (@prime_of_check) h246
  have h236 := part_20724_236_240 Nat.Prime (@prime_of_check) h241
  have h231 := part_20724_231_235 Nat.Prime (@prime_of_check) h236
  have h226 := part_20724_226_230 Nat.Prime (@prime_of_check) h231
  have h221 := part_20724_221_225 Nat.Prime (@prime_of_check) h226
  have h216 := part_20724_216_220 Nat.Prime (@prime_of_check) h221
  have h211 := part_20724_211_215 Nat.Prime (@prime_of_check) h216
  have h206 := part_20724_206_210 Nat.Prime (@prime_of_check) h211
  have h201 := part_20724_201_205 Nat.Prime (@prime_of_check) h206
  have h196 := part_20724_196_200 Nat.Prime (@prime_of_check) h201
  have h191 := part_20724_191_195 Nat.Prime (@prime_of_check) h196
  have h186 := part_20724_186_190 Nat.Prime (@prime_of_check) h191
  have h181 := part_20724_181_185 Nat.Prime (@prime_of_check) h186
  have h176 := part_20724_176_180 Nat.Prime (@prime_of_check) h181
  have h171 := part_20724_171_175 Nat.Prime (@prime_of_check) h176
  have h166 := part_20724_166_170 Nat.Prime (@prime_of_check) h171
  have h161 := part_20724_161_165 Nat.Prime (@prime_of_check) h166
  have h156 := part_20724_156_160 Nat.Prime (@prime_of_check) h161
  have h151 := part_20724_151_155 Nat.Prime (@prime_of_check) h156
  have h146 := part_20724_146_150 Nat.Prime (@prime_of_check) h151
  have h141 := part_20724_141_145 Nat.Prime (@prime_of_check) h146
  have h136 := part_20724_136_140 Nat.Prime (@prime_of_check) h141
  have h131 := part_20724_131_135 Nat.Prime (@prime_of_check) h136
  have h126 := part_20724_126_130 Nat.Prime (@prime_of_check) h131
  have h121 := part_20724_121_125 Nat.Prime (@prime_of_check) h126
  have h116 := part_20724_116_120 Nat.Prime (@prime_of_check) h121
  have h111 := part_20724_111_115 Nat.Prime (@prime_of_check) h116
  have h106 := part_20724_106_110 Nat.Prime (@prime_of_check) h111
  have h101 := part_20724_101_105 Nat.Prime (@prime_of_check) h106
  have h97 := part_20724_97_100 Nat.Prime (@prime_of_check) h101
  have h93 := part_20724_93_96 Nat.Prime (@prime_of_check) h97
  have h89 := part_20724_89_92 Nat.Prime (@prime_of_check) h93
  have h85 := part_20724_85_88 Nat.Prime (@prime_of_check) h89
  have h81 := part_20724_81_84 Nat.Prime (@prime_of_check) h85
  have h77 := part_20724_77_80 Nat.Prime (@prime_of_check) h81
  have h73 := part_20724_73_76 Nat.Prime (@prime_of_check) h77
  have h69 := part_20724_69_72 Nat.Prime (@prime_of_check) h73
  have h65 := part_20724_65_68 Nat.Prime (@prime_of_check) h69
  have h61 := part_20724_61_64 Nat.Prime (@prime_of_check) h65
  have h57 := part_20724_57_60 Nat.Prime (@prime_of_check) h61
  have h53 := part_20724_53_56 Nat.Prime (@prime_of_check) h57
  have h49 := part_20724_49_52 Nat.Prime (@prime_of_check) h53
  have h45 := part_20724_45_48 Nat.Prime (@prime_of_check) h49
  have h41 := part_20724_41_44 Nat.Prime (@prime_of_check) h45
  have h37 := part_20724_37_40 Nat.Prime (@prime_of_check) h41
  have h33 := part_20724_33_36 Nat.Prime (@prime_of_check) h37
  have h29 := part_20724_29_32 Nat.Prime (@prime_of_check) h33
  have h25 := part_20724_25_28 Nat.Prime (@prime_of_check) h29
  have h21 := part_20724_21_24 Nat.Prime (@prime_of_check) h25
  have h17 := part_20724_17_20 Nat.Prime (@prime_of_check) h21
  have h13 := part_20724_13_16 Nat.Prime (@prime_of_check) h17
  have h9 := part_20724_9_12 Nat.Prime (@prime_of_check) h13
  have h5 := part_20724_5_8 Nat.Prime (@prime_of_check) h9
  have h2 := part_20724_2_4 Nat.Prime (@prime_of_check) h5
  have h1 := part_20724_1_1 Nat.Prime (@prime_of_check) h2
  exact h1
#print axioms prime_20724_from_1
end PrimeStep
