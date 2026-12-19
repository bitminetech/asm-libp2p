import Models.CheckEventX86_64Entry

namespace Libp2p.CheckEvent.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

def locate (c : Call) : Gate → Word
  | .g0 => c.base+4
  | .g2 => c.base+17
  | .g4 => c.base+29
  | .g5 => c.base+39
  | .g7 => c.base+56
  | .g9 => c.base+60
  | .g10 => c.base+66
  | .g11 => c.base+76
  | .g13 => c.base+81
  | .g14 => c.base+87
  | .g16 => c.base+92
  | .g17 => c.base+98
  | .g18 => c.base+108
  | .g20 => c.base+113
  | .g21 => c.base+119
  | .g22 => c.base+129
  | .g24 => c.base+145
  | .g26 => c.base+161
  | .g28 => c.base+166
  | .g29 => c.base+172
  | .g30 => c.base+182
  | .g32 => c.base+187
  | .g33 => c.base+193
  | .g34 => c.base+203
  | .g36 => c.base+208
  | .g37 => c.base+214
  | .g38 => c.base+227
  | .g40 => c.base+241
  | .g42 => c.base+255
  | .g43 => c.base+261
  | .g46 => c.base+278
  | .g48 => c.base+283
  | .g49 => c.base+289
  | .g51 => c.base+294
  | .g52 => c.base+304
  | .g53 => c.base+314
  | .g55 => c.base+328
  | .g56 => c.base+338
  | .g59 _ _ => c.base+352
  | .g60 _ _ => c.base+365
  | .g62 _ _ => c.base+378
  | .g63 _ _ => c.base+391
  | .g65 _ _ _ _ => c.base+398
  | .g67 _ _ _ _ => c.base+411
  | .g70 _ _ => c.base+425
  | .g74 => c.base+449
  | .g76 => c.base+454
  | .g77 => c.base+460
  | .g78 => c.base+470
  | .g81 => c.base+490
  | .g83 => c.base+495
  | .g84 => c.base+501
  | .g86 => c.base+506
  | .g87 => c.base+512
  | .g89 => c.base+517
  | .g90 => c.base+523
  | .g92 => c.base+537
  | .g93 => c.base+549
  | .g95 => c.base+565
  | .g97 => c.base+570
  | .g98 => c.base+576
  | .g100 => c.base+590
  | .g101 => c.base+602
  | .g103 => c.base+618
  | .g105 => c.base+623
  | .g106 => c.base+629
  | .g107 => c.base+639
  | .g109 => c.base+653
  | .g110 => c.base+663
  | .g112 => c.base+677
  | .g113 => c.base+689
  | .g115 => c.base+705
  | .g120 => c.base+732
  | .g121 => c.base+741
  | .g123 => c.base+746
  | .g124 => c.base+752
  | .g125 => c.base+762
  | .g127 => c.base+776
  | .g128 => c.base+786
  | .g130 => c.base+791
  | .g131 => c.base+797
  | .g132 => c.base+807
  | .g134 => c.base+821
  | .g135 => c.base+831
  | .g137 => c.base+836
  | .g138 => c.base+842
  | .g139 => c.base+852
  | .g141 => c.base+857
  | .g142 => c.base+863
  | .g143 => c.base+876
  | .g145 => c.base+890
  | .g146 => c.base+902
  | .g148 => c.base+921
  | .g150 => c.base+926
  | .g151 => c.base+932
  | .g152 => c.base+942
  | .g154 => c.base+956
  | .g155 => c.base+962
  | .g158 => c.base+979
  | .g160 => c.base+993
  | .g161 => c.base+1005
  | .g163 => c.base+1021
  | .g165 => c.base+1026
  | .g166 => c.base+1032
  | .g168 => c.base+1046
  | .g169 => c.base+1058
  | .g171 => c.base+1074
  | .g173 => c.base+1079
  | .g174 => c.base+1089
  | .g175 => c.base+1099
  | .g177 => c.base+1113
  | .g178 => c.base+1125
  | .g180 => c.base+1141
  | .g185 => c.base+1168
  | .g186 => c.base+1177
  | .g190 => c.base+1197
  | .g191 => c.base+1206
  | .g195 => c.base+1222
  | .g196 => c.base+1227
  | .g198 => c.base+1229
  | .g199 => c.base+1235
  | .g200 => c.base+1241
  | .g202 => c.base+1251
  | .g203 => c.base+1257
  | .g205 => c.base+1267
  | .g206 => c.base+1275
  | .g208 => c.base+1287
  | .g210 => c.base+1289
  | .g211 => c.base+1295
  | .g212 => c.base+1301
  | .g214 => c.base+1314
  | .g215 => c.base+1323
  | .g217 => c.base+1335
  | .g219 => c.base+1347
  | .bad => c.base+1349
  | .ok => c.base+1356
  | .address => c.base+1363

def events (c : Call) : Gate → List Observation
  | .g0 => [⟨c.base+4,3,(some (c.a.bound,8)),none⟩, ⟨c.base+7,4,none,none⟩, ⟨c.base+11,6,none,none⟩]
  | .g2 => [⟨c.base+17,3,(some (c.a.input + word 0,8)),none⟩, ⟨c.base+20,3,none,none⟩, ⟨c.base+23,6,none,none⟩]
  | .g4 => [⟨c.base+29,4,none,none⟩, ⟨c.base+33,6,none,none⟩]
  | .g5 => [⟨c.base+39,3,none,none⟩, ⟨c.base+42,4,none,none⟩, ⟨c.base+46,4,none,none⟩, ⟨c.base+50,6,none,none⟩]
  | .g7 => [⟨c.base+56,4,(some (c.a.input + word 8,8)),none⟩]
  | .g9 => [⟨c.base+60,4,none,none⟩, ⟨c.base+64,2,none,none⟩]
  | .g10 => [⟨c.base+66,4,none,none⟩, ⟨c.base+70,6,none,none⟩]
  | .g11 => [⟨c.base+76,5,none,none⟩]
  | .g13 => [⟨c.base+81,4,none,none⟩, ⟨c.base+85,2,none,none⟩]
  | .g14 => [⟨c.base+87,5,none,none⟩]
  | .g16 => [⟨c.base+92,4,none,none⟩, ⟨c.base+96,2,none,none⟩]
  | .g17 => [⟨c.base+98,4,none,none⟩, ⟨c.base+102,6,none,none⟩]
  | .g18 => [⟨c.base+108,5,none,none⟩]
  | .g20 => [⟨c.base+113,4,none,none⟩, ⟨c.base+117,2,none,none⟩]
  | .g21 => [⟨c.base+119,4,none,none⟩, ⟨c.base+123,6,none,none⟩]
  | .g22 => [⟨c.base+129,4,(some (c.a.input + word 24,8)),none⟩, ⟨c.base+133,6,none,none⟩, ⟨c.base+139,6,none,none⟩]
  | .g24 => [⟨c.base+145,3,none,none⟩, ⟨c.base+148,4,none,none⟩, ⟨c.base+152,3,none,none⟩, ⟨c.base+155,6,none,none⟩]
  | .g26 => [⟨c.base+161,5,none,none⟩]
  | .g28 => [⟨c.base+166,4,none,none⟩, ⟨c.base+170,2,none,none⟩]
  | .g29 => [⟨c.base+172,4,none,none⟩, ⟨c.base+176,6,none,none⟩]
  | .g30 => [⟨c.base+182,5,none,none⟩]
  | .g32 => [⟨c.base+187,4,none,none⟩, ⟨c.base+191,2,none,none⟩]
  | .g33 => [⟨c.base+193,4,none,none⟩, ⟨c.base+197,6,none,none⟩]
  | .g34 => [⟨c.base+203,5,none,none⟩]
  | .g36 => [⟨c.base+208,4,none,none⟩, ⟨c.base+212,2,none,none⟩]
  | .g37 => [⟨c.base+214,7,none,none⟩, ⟨c.base+221,6,none,none⟩]
  | .g38 => [⟨c.base+227,4,(some (c.a.input + word 56,8)),none⟩, ⟨c.base+231,4,none,none⟩, ⟨c.base+235,6,none,none⟩]
  | .g40 => [⟨c.base+241,4,(some (c.a.input + word 112,8)),none⟩, ⟨c.base+245,4,none,none⟩, ⟨c.base+249,6,none,none⟩]
  | .g42 => [⟨c.base+255,4,none,none⟩, ⟨c.base+259,2,none,none⟩]
  | .g43 => [⟨c.base+261,7,(some (c.a.state + word 1520,8)),none⟩, ⟨c.base+268,4,none,none⟩, ⟨c.base+272,6,none,none⟩]
  | .g46 => [⟨c.base+278,5,none,none⟩]
  | .g48 => [⟨c.base+283,4,none,none⟩, ⟨c.base+287,2,none,none⟩]
  | .g49 => [⟨c.base+289,5,none,none⟩]
  | .g51 => [⟨c.base+294,4,none,none⟩, ⟨c.base+298,6,none,none⟩]
  | .g52 => [⟨c.base+304,4,none,none⟩, ⟨c.base+308,6,none,none⟩]
  | .g53 => [⟨c.base+314,4,(some (c.a.input + word 32,8)),none⟩, ⟨c.base+318,4,none,none⟩, ⟨c.base+322,6,none,none⟩]
  | .g55 => [⟨c.base+328,4,none,none⟩, ⟨c.base+332,6,none,none⟩]
  | .g56 => [⟨c.base+338,3,none,none⟩, ⟨c.base+341,4,none,none⟩, ⟨c.base+345,3,none,none⟩, ⟨c.base+348,4,none,none⟩]
  | .g59 _ _ => [⟨c.base+352,7,none,none⟩, ⟨c.base+359,6,none,none⟩]
  | .g60 off _ => [⟨c.base+365,3,(some (c.a.input + word off,8)),none⟩, ⟨c.base+368,4,none,none⟩, ⟨c.base+372,6,none,none⟩]
  | .g62 _ _ => [⟨c.base+378,7,none,none⟩, ⟨c.base+385,6,none,none⟩]
  | .g63 _ _ => [⟨c.base+391,3,none,none⟩, ⟨c.base+394,4,none,none⟩]
  | .g65 _ _ pos _ => [⟨c.base+398,3,(some (c.a.input + word pos,1)),none⟩, ⟨c.base+401,4,none,none⟩, ⟨c.base+405,6,none,none⟩]
  | .g67 _ _ _ _ => [⟨c.base+411,4,none,none⟩, ⟨c.base+415,4,none,none⟩, ⟨c.base+419,4,none,none⟩, ⟨c.base+423,2,none,none⟩]
  | .g70 _ _ => [⟨c.base+425,7,none,none⟩, ⟨c.base+432,7,none,none⟩, ⟨c.base+439,4,none,none⟩, ⟨c.base+443,4,none,none⟩, ⟨c.base+447,2,none,none⟩]
  | .g74 => [⟨c.base+449,5,none,none⟩]
  | .g76 => [⟨c.base+454,4,none,none⟩, ⟨c.base+458,2,none,none⟩]
  | .g77 => [⟨c.base+460,4,none,none⟩, ⟨c.base+464,6,none,none⟩]
  | .g78 => [⟨c.base+470,4,(some (c.a.input + word 24,8)),none⟩, ⟨c.base+474,3,none,none⟩, ⟨c.base+477,4,none,none⟩, ⟨c.base+481,3,none,none⟩, ⟨c.base+484,6,none,none⟩]
  | .g81 => [⟨c.base+490,5,none,none⟩]
  | .g83 => [⟨c.base+495,4,none,none⟩, ⟨c.base+499,2,none,none⟩]
  | .g84 => [⟨c.base+501,5,none,none⟩]
  | .g86 => [⟨c.base+506,4,none,none⟩, ⟨c.base+510,2,none,none⟩]
  | .g87 => [⟨c.base+512,5,none,none⟩]
  | .g89 => [⟨c.base+517,4,none,none⟩, ⟨c.base+521,2,none,none⟩]
  | .g90 => [⟨c.base+523,4,(some (c.a.input + word 16,8)),none⟩, ⟨c.base+527,4,none,none⟩, ⟨c.base+531,6,none,none⟩]
  | .g92 => [⟨c.base+537,6,none,none⟩, ⟨c.base+543,6,none,none⟩]
  | .g93 => [⟨c.base+549,3,none,none⟩, ⟨c.base+552,4,none,none⟩, ⟨c.base+556,3,none,none⟩, ⟨c.base+559,6,none,none⟩]
  | .g95 => [⟨c.base+565,5,none,none⟩]
  | .g97 => [⟨c.base+570,4,none,none⟩, ⟨c.base+574,2,none,none⟩]
  | .g98 => [⟨c.base+576,4,(some (c.a.input + word 16,8)),none⟩, ⟨c.base+580,4,none,none⟩, ⟨c.base+584,6,none,none⟩]
  | .g100 => [⟨c.base+590,6,none,none⟩, ⟨c.base+596,6,none,none⟩]
  | .g101 => [⟨c.base+602,3,none,none⟩, ⟨c.base+605,4,none,none⟩, ⟨c.base+609,3,none,none⟩, ⟨c.base+612,6,none,none⟩]
  | .g103 => [⟨c.base+618,5,none,none⟩]
  | .g105 => [⟨c.base+623,4,none,none⟩, ⟨c.base+627,2,none,none⟩]
  | .g106 => [⟨c.base+629,4,none,none⟩, ⟨c.base+633,6,none,none⟩]
  | .g107 => [⟨c.base+639,4,(some (c.a.input + word 16,8)),none⟩, ⟨c.base+643,4,none,none⟩, ⟨c.base+647,6,none,none⟩]
  | .g109 => [⟨c.base+653,4,none,none⟩, ⟨c.base+657,6,none,none⟩]
  | .g110 => [⟨c.base+663,4,(some (c.a.input + word 56,8)),none⟩, ⟨c.base+667,4,none,none⟩, ⟨c.base+671,6,none,none⟩]
  | .g112 => [⟨c.base+677,6,none,none⟩, ⟨c.base+683,6,none,none⟩]
  | .g113 => [⟨c.base+689,3,none,none⟩, ⟨c.base+692,4,none,none⟩, ⟨c.base+696,3,none,none⟩, ⟨c.base+699,6,none,none⟩]
  | .g115 => [⟨c.base+705,3,none,none⟩, ⟨c.base+708,4,none,none⟩, ⟨c.base+712,7,(some (c.a.state + word 696,8)),none⟩, ⟨c.base+719,4,(some (c.a.input + word 64,8)),none⟩, ⟨c.base+723,3,none,none⟩, ⟨c.base+726,6,none,none⟩]
  | .g120 => [⟨c.base+732,3,none,none⟩, ⟨c.base+735,6,none,none⟩]
  | .g121 => [⟨c.base+741,5,none,none⟩]
  | .g123 => [⟨c.base+746,4,none,none⟩, ⟨c.base+750,2,none,none⟩]
  | .g124 => [⟨c.base+752,4,none,none⟩, ⟨c.base+756,6,none,none⟩]
  | .g125 => [⟨c.base+762,4,(some (c.a.input + word 24,8)),none⟩, ⟨c.base+766,4,none,none⟩, ⟨c.base+770,6,none,none⟩]
  | .g127 => [⟨c.base+776,4,none,none⟩, ⟨c.base+780,6,none,none⟩]
  | .g128 => [⟨c.base+786,5,none,none⟩]
  | .g130 => [⟨c.base+791,4,none,none⟩, ⟨c.base+795,2,none,none⟩]
  | .g131 => [⟨c.base+797,4,none,none⟩, ⟨c.base+801,6,none,none⟩]
  | .g132 => [⟨c.base+807,4,(some (c.a.input + word 24,8)),none⟩, ⟨c.base+811,4,none,none⟩, ⟨c.base+815,6,none,none⟩]
  | .g134 => [⟨c.base+821,4,none,none⟩, ⟨c.base+825,6,none,none⟩]
  | .g135 => [⟨c.base+831,5,none,none⟩]
  | .g137 => [⟨c.base+836,4,none,none⟩, ⟨c.base+840,2,none,none⟩]
  | .g138 => [⟨c.base+842,4,none,none⟩, ⟨c.base+846,6,none,none⟩]
  | .g139 => [⟨c.base+852,5,none,none⟩]
  | .g141 => [⟨c.base+857,4,none,none⟩, ⟨c.base+861,2,none,none⟩]
  | .g142 => [⟨c.base+863,7,none,none⟩, ⟨c.base+870,6,none,none⟩]
  | .g143 => [⟨c.base+876,4,(some (c.a.input + word 16,8)),none⟩, ⟨c.base+880,4,none,none⟩, ⟨c.base+884,6,none,none⟩]
  | .g145 => [⟨c.base+890,6,none,none⟩, ⟨c.base+896,6,none,none⟩]
  | .g146 => [⟨c.base+902,3,none,none⟩, ⟨c.base+905,7,none,none⟩, ⟨c.base+912,3,none,none⟩, ⟨c.base+915,6,none,none⟩]
  | .g148 => [⟨c.base+921,5,none,none⟩]
  | .g150 => [⟨c.base+926,4,none,none⟩, ⟨c.base+930,2,none,none⟩]
  | .g151 => [⟨c.base+932,4,none,none⟩, ⟨c.base+936,6,none,none⟩]
  | .g152 => [⟨c.base+942,4,(some (c.a.input + word 16,8)),none⟩, ⟨c.base+946,4,none,none⟩, ⟨c.base+950,6,none,none⟩]
  | .g154 => [⟨c.base+956,4,none,none⟩, ⟨c.base+960,2,none,none⟩]
  | .g155 => [⟨c.base+962,7,(some (c.a.state + word 1216,8)),none⟩, ⟨c.base+969,4,none,none⟩, ⟨c.base+973,6,none,none⟩]
  | .g158 => [⟨c.base+979,4,(some (c.a.input + word 24,8)),none⟩, ⟨c.base+983,4,none,none⟩, ⟨c.base+987,6,none,none⟩]
  | .g160 => [⟨c.base+993,6,none,none⟩, ⟨c.base+999,6,none,none⟩]
  | .g161 => [⟨c.base+1005,3,none,none⟩, ⟨c.base+1008,4,none,none⟩, ⟨c.base+1012,3,none,none⟩, ⟨c.base+1015,6,none,none⟩]
  | .g163 => [⟨c.base+1021,5,none,none⟩]
  | .g165 => [⟨c.base+1026,4,none,none⟩, ⟨c.base+1030,2,none,none⟩]
  | .g166 => [⟨c.base+1032,4,(some (c.a.input + word 16,8)),none⟩, ⟨c.base+1036,4,none,none⟩, ⟨c.base+1040,6,none,none⟩]
  | .g168 => [⟨c.base+1046,6,none,none⟩, ⟨c.base+1052,6,none,none⟩]
  | .g169 => [⟨c.base+1058,3,none,none⟩, ⟨c.base+1061,4,none,none⟩, ⟨c.base+1065,3,none,none⟩, ⟨c.base+1068,6,none,none⟩]
  | .g171 => [⟨c.base+1074,5,none,none⟩]
  | .g173 => [⟨c.base+1079,4,none,none⟩, ⟨c.base+1083,6,none,none⟩]
  | .g174 => [⟨c.base+1089,4,none,none⟩, ⟨c.base+1093,6,none,none⟩]
  | .g175 => [⟨c.base+1099,4,(some (c.a.input + word 24,8)),none⟩, ⟨c.base+1103,4,none,none⟩, ⟨c.base+1107,6,none,none⟩]
  | .g177 => [⟨c.base+1113,6,none,none⟩, ⟨c.base+1119,6,none,none⟩]
  | .g178 => [⟨c.base+1125,3,none,none⟩, ⟨c.base+1128,4,none,none⟩, ⟨c.base+1132,3,none,none⟩, ⟨c.base+1135,6,none,none⟩]
  | .g180 => [⟨c.base+1141,7,(some (c.a.state + word 688,8)),none⟩, ⟨c.base+1148,3,none,none⟩, ⟨c.base+1151,4,none,none⟩, ⟨c.base+1155,4,(some (c.a.input + word 32,8)),none⟩, ⟨c.base+1159,3,none,none⟩, ⟨c.base+1162,6,none,none⟩]
  | .g185 => [⟨c.base+1168,3,none,none⟩, ⟨c.base+1171,6,none,none⟩]
  | .g186 => [⟨c.base+1177,3,none,none⟩, ⟨c.base+1180,4,none,none⟩, ⟨c.base+1184,4,(some (c.a.input + word 40,8)),none⟩, ⟨c.base+1188,3,none,none⟩, ⟨c.base+1191,6,none,none⟩]
  | .g190 => [⟨c.base+1197,3,none,none⟩, ⟨c.base+1200,6,none,none⟩]
  | .g191 => [⟨c.base+1206,3,none,none⟩, ⟨c.base+1209,4,none,none⟩, ⟨c.base+1213,4,(some (c.a.input + word 48,8)),none⟩, ⟨c.base+1217,3,none,none⟩, ⟨c.base+1220,2,none,none⟩]
  | .g195 => [⟨c.base+1222,3,none,none⟩, ⟨c.base+1225,2,none,none⟩]
  | .g196 => [⟨c.base+1227,2,none,none⟩]
  | .g198 => [⟨c.base+1229,4,none,none⟩, ⟨c.base+1233,2,none,none⟩]
  | .g199 => [⟨c.base+1235,4,none,none⟩, ⟨c.base+1239,2,none,none⟩]
  | .g200 => [⟨c.base+1241,4,(some (c.a.input + word 24,8)),none⟩, ⟨c.base+1245,4,none,none⟩, ⟨c.base+1249,2,none,none⟩]
  | .g202 => [⟨c.base+1251,4,none,none⟩, ⟨c.base+1255,2,none,none⟩]
  | .g203 => [⟨c.base+1257,4,(some (c.a.input + word 32,8)),none⟩, ⟨c.base+1261,4,none,none⟩, ⟨c.base+1265,2,none,none⟩]
  | .g205 => [⟨c.base+1267,6,none,none⟩, ⟨c.base+1273,2,none,none⟩]
  | .g206 => [⟨c.base+1275,3,none,none⟩, ⟨c.base+1278,4,none,none⟩, ⟨c.base+1282,3,none,none⟩, ⟨c.base+1285,2,none,none⟩]
  | .g208 => [⟨c.base+1287,2,none,none⟩]
  | .g210 => [⟨c.base+1289,4,none,none⟩, ⟨c.base+1293,2,none,none⟩]
  | .g211 => [⟨c.base+1295,4,none,none⟩, ⟨c.base+1299,2,none,none⟩]
  | .g212 => [⟨c.base+1301,7,(some (c.a.state + word 1520,8)),none⟩, ⟨c.base+1308,4,none,none⟩, ⟨c.base+1312,2,none,none⟩]
  | .g214 => [⟨c.base+1314,7,none,none⟩, ⟨c.base+1321,2,none,none⟩]
  | .g215 => [⟨c.base+1323,4,(some (c.a.input + word 56,8)),none⟩, ⟨c.base+1327,6,none,none⟩, ⟨c.base+1333,2,none,none⟩]
  | .g217 => [⟨c.base+1335,3,none,none⟩, ⟨c.base+1338,4,none,none⟩, ⟨c.base+1342,3,none,none⟩, ⟨c.base+1345,2,none,none⟩]
  | .g219 => [⟨c.base+1347,2,none,none⟩]
  | _ => []

def registers (c : Call) (t : Cpu) : Gate → Prop
  | .g0 => t.regs.rdi = c.a.input ∧ t.regs.rsi = c.a.bound ∧ t.regs.rdx = c.a.state
  | .g2 => t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rax = c.a.q.extent
  | .g4 => t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rcx = c.a.q.event 0
  | .g5 => t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rcx = c.a.q.event 0
  | .g7 => t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rcx = c.a.q.event 0
  | .g9 => t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rcx = c.a.q.event 0 ∧ t.regs.r8 = c.a.q.event 8
  | .g10 => t.regs.rdi = c.a.input ∧ t.regs.rcx = c.a.q.event 0
  | .g11 => t.regs.rdi = c.a.input
  | .g13 => t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rcx = c.a.q.event 0 ∧ t.regs.r8 = c.a.q.event 8
  | .g14 => True
  | .g16 => t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rcx = c.a.q.event 0 ∧ t.regs.r8 = c.a.q.event 8
  | .g17 => t.regs.rcx = c.a.q.event 0
  | .g18 => True
  | .g20 => t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rcx = c.a.q.event 0 ∧ t.regs.r8 = c.a.q.event 8
  | .g21 => t.regs.rdi = c.a.input ∧ t.regs.rcx = c.a.q.event 0
  | .g22 => t.regs.rdi = c.a.input ∧ t.regs.rcx = c.a.q.event 0
  | .g24 => t.regs.rcx = c.a.q.event 0 ∧ t.regs.rax = c.a.q.event 24
  | .g26 => True
  | .g28 => t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rcx = c.a.q.event 0 ∧ t.regs.r8 = c.a.q.event 8
  | .g29 => t.regs.rcx = c.a.q.event 0
  | .g30 => True
  | .g32 => t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rcx = c.a.q.event 0 ∧ t.regs.r8 = c.a.q.event 8
  | .g33 => t.regs.rcx = c.a.q.event 0
  | .g34 => True
  | .g36 => t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rcx = c.a.q.event 0 ∧ t.regs.r8 = c.a.q.event 8
  | .g37 => t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rcx = c.a.q.event 0
  | .g38 => t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state
  | .g40 => t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state
  | .g42 => t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rax = c.a.q.event 112
  | .g43 => t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state
  | .g46 => t.regs.rdi = c.a.input
  | .g48 => t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rcx = c.a.q.event 0 ∧ t.regs.r8 = c.a.q.event 8
  | .g49 => True
  | .g51 => t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rcx = c.a.q.event 0 ∧ t.regs.r8 = c.a.q.event 8
  | .g52 => t.regs.rdi = c.a.input ∧ t.regs.rcx = c.a.q.event 0
  | .g53 => t.regs.rdi = c.a.input ∧ t.regs.rcx = c.a.q.event 0
  | .g55 => t.regs.rdi = c.a.input ∧ t.regs.rcx = c.a.q.event 0 ∧ t.regs.rax = c.a.q.event 32
  | .g56 => t.regs.rdi = c.a.input ∧ t.regs.rcx = c.a.q.event 0 ∧ t.regs.rax = c.a.q.event 32
  | .g59 off n => t.regs.rax = word n ∧ t.regs.r9 = (c.a.q.event 0 - word off) ∧ t.regs.r10 = (c.a.input + word off)
  | .g60 off n => t.regs.rax = word n ∧ t.regs.r9 = (c.a.q.event 0 - word off) ∧ t.regs.r10 = (c.a.input + word off)
  | .g62 off n => t.regs.r8 = c.a.q.event off ∧ t.regs.rax = word n ∧ t.regs.r9 = (c.a.q.event 0 - word off) ∧ t.regs.r10 = (c.a.input + word off)
  | .g63 off n => t.regs.r8 = c.a.q.event off ∧ t.regs.rax = word n ∧ t.regs.r9 = (c.a.q.event 0 - word off) ∧ t.regs.r10 = (c.a.input + word off)
  | .g65 off n pos len => t.regs.rsi = (c.a.input + word pos) ∧ t.regs.r8 = word len ∧ t.regs.rax = word n ∧ t.regs.r9 = (c.a.q.event 0 - word off) ∧ t.regs.r10 = (c.a.input + word off)
  | .g67 off n pos len => t.regs.rsi = (c.a.input + word pos) ∧ t.regs.r8 = word len ∧ t.regs.rax = word n ∧ t.regs.r9 = (c.a.q.event 0 - word off) ∧ t.regs.r10 = (c.a.input + word off)
  | .g70 off n => t.regs.rax = word n ∧ t.regs.r9 = (c.a.q.event 0 - word off) ∧ t.regs.r10 = (c.a.input + word off)
  | .g74 => True
  | .g76 => t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rcx = c.a.q.event 0 ∧ t.regs.r8 = c.a.q.event 8
  | .g77 => t.regs.rdi = c.a.input ∧ t.regs.rcx = c.a.q.event 0
  | .g78 => t.regs.rdi = c.a.input ∧ t.regs.rcx = c.a.q.event 0
  | .g81 => True
  | .g83 => t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rcx = c.a.q.event 0 ∧ t.regs.r8 = c.a.q.event 8
  | .g84 => True
  | .g86 => t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rcx = c.a.q.event 0 ∧ t.regs.r8 = c.a.q.event 8
  | .g87 => True
  | .g89 => t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rcx = c.a.q.event 0 ∧ t.regs.r8 = c.a.q.event 8
  | .g90 => t.regs.rdi = c.a.input ∧ t.regs.rcx = c.a.q.event 0
  | .g92 => t.regs.rcx = c.a.q.event 0 ∧ t.regs.rax = c.a.q.event 16
  | .g93 => t.regs.rcx = c.a.q.event 0 ∧ t.regs.rax = c.a.q.event 16
  | .g95 => True
  | .g97 => t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rcx = c.a.q.event 0 ∧ t.regs.r8 = c.a.q.event 8
  | .g98 => t.regs.rdi = c.a.input ∧ t.regs.rcx = c.a.q.event 0
  | .g100 => t.regs.rcx = c.a.q.event 0 ∧ t.regs.rax = c.a.q.event 16
  | .g101 => t.regs.rcx = c.a.q.event 0 ∧ t.regs.rax = c.a.q.event 16
  | .g103 => True
  | .g105 => t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rcx = c.a.q.event 0 ∧ t.regs.r8 = c.a.q.event 8
  | .g106 => t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rcx = c.a.q.event 0
  | .g107 => t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rcx = c.a.q.event 0
  | .g109 => t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rcx = c.a.q.event 0 ∧ t.regs.rax = c.a.q.event 16
  | .g110 => t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rcx = c.a.q.event 0
  | .g112 => t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rcx = c.a.q.event 0 ∧ t.regs.rax = c.a.q.event 56
  | .g113 => t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rcx = c.a.q.event 0 ∧ t.regs.rax = c.a.q.event 56
  | .g115 => t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rax = c.a.q.event 56 ∧ t.regs.r9 = (c.a.q.event 0 - 72#64)
  | .g120 => t.regs.rax = c.a.q.event 64 ∧ t.regs.r9 = (((c.a.q.event 0 - 72#64) - c.a.q.event 56) &&& 0xfffffffffffffff8#64)
  | .g121 => True
  | .g123 => t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rcx = c.a.q.event 0 ∧ t.regs.r8 = c.a.q.event 8
  | .g124 => t.regs.rdi = c.a.input ∧ t.regs.rcx = c.a.q.event 0
  | .g125 => t.regs.rdi = c.a.input
  | .g127 => t.regs.rax = c.a.q.event 24
  | .g128 => True
  | .g130 => t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rcx = c.a.q.event 0 ∧ t.regs.r8 = c.a.q.event 8
  | .g131 => t.regs.rdi = c.a.input ∧ t.regs.rcx = c.a.q.event 0
  | .g132 => t.regs.rdi = c.a.input
  | .g134 => t.regs.rax = c.a.q.event 24
  | .g135 => True
  | .g137 => t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rcx = c.a.q.event 0 ∧ t.regs.r8 = c.a.q.event 8
  | .g138 => t.regs.rcx = c.a.q.event 0
  | .g139 => True
  | .g141 => t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rcx = c.a.q.event 0 ∧ t.regs.r8 = c.a.q.event 8
  | .g142 => t.regs.rdi = c.a.input ∧ t.regs.rcx = c.a.q.event 0
  | .g143 => t.regs.rdi = c.a.input ∧ t.regs.rcx = c.a.q.event 0
  | .g145 => t.regs.rcx = c.a.q.event 0 ∧ t.regs.rax = c.a.q.event 16
  | .g146 => t.regs.rcx = c.a.q.event 0 ∧ t.regs.rax = c.a.q.event 16
  | .g148 => True
  | .g150 => t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rcx = c.a.q.event 0 ∧ t.regs.r8 = c.a.q.event 8
  | .g151 => t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rcx = c.a.q.event 0
  | .g152 => t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rcx = c.a.q.event 0
  | .g154 => t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rcx = c.a.q.event 0 ∧ t.regs.rax = c.a.q.event 16
  | .g155 => t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rcx = c.a.q.event 0
  | .g158 => t.regs.rdi = c.a.input ∧ t.regs.rcx = c.a.q.event 0
  | .g160 => t.regs.rcx = c.a.q.event 0 ∧ t.regs.rax = c.a.q.event 24
  | .g161 => t.regs.rcx = c.a.q.event 0 ∧ t.regs.rax = c.a.q.event 24
  | .g163 => True
  | .g165 => t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rcx = c.a.q.event 0 ∧ t.regs.r8 = c.a.q.event 8
  | .g166 => t.regs.rdi = c.a.input ∧ t.regs.rcx = c.a.q.event 0
  | .g168 => t.regs.rcx = c.a.q.event 0 ∧ t.regs.rax = c.a.q.event 16
  | .g169 => t.regs.rcx = c.a.q.event 0 ∧ t.regs.rax = c.a.q.event 16
  | .g171 => True
  | .g173 => t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rcx = c.a.q.event 0 ∧ t.regs.r8 = c.a.q.event 8
  | .g174 => t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rcx = c.a.q.event 0
  | .g175 => t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rcx = c.a.q.event 0
  | .g177 => t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rcx = c.a.q.event 0 ∧ t.regs.rax = c.a.q.event 24
  | .g178 => t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rcx = c.a.q.event 0 ∧ t.regs.rax = c.a.q.event 24
  | .g180 => t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rax = c.a.q.event 24 ∧ t.regs.r9 = (c.a.q.event 0 - 56#64)
  | .g185 => t.regs.rdi = c.a.input ∧ t.regs.rax = c.a.q.event 32 ∧ t.regs.r9 = (((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 0xfffffffffffffff8#64) ∧ t.regs.r10 = c.a.q.state 688
  | .g186 => t.regs.rdi = c.a.input ∧ t.regs.rax = c.a.q.event 32 ∧ t.regs.r9 = (((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 0xfffffffffffffff8#64) ∧ t.regs.r10 = c.a.q.state 688
  | .g190 => t.regs.rdi = c.a.input ∧ t.regs.rax = c.a.q.event 40 ∧ t.regs.r9 = (((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 0xfffffffffffffff8#64) - c.a.q.event 32) &&& 0xfffffffffffffff8#64) ∧ t.regs.r10 = c.a.q.state 688
  | .g191 => t.regs.rdi = c.a.input ∧ t.regs.rax = c.a.q.event 40 ∧ t.regs.r9 = (((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 0xfffffffffffffff8#64) - c.a.q.event 32) &&& 0xfffffffffffffff8#64) ∧ t.regs.r10 = c.a.q.state 688
  | .g195 => t.regs.rax = c.a.q.event 48 ∧ t.regs.r9 = (((((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 0xfffffffffffffff8#64) - c.a.q.event 32) &&& 0xfffffffffffffff8#64) - c.a.q.event 40) &&& 0xfffffffffffffff8#64)
  | .g196 => True
  | .g198 => t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rcx = c.a.q.event 0 ∧ t.regs.r8 = c.a.q.event 8
  | .g199 => t.regs.rdi = c.a.input ∧ t.regs.rcx = c.a.q.event 0
  | .g200 => t.regs.rdi = c.a.input ∧ t.regs.rcx = c.a.q.event 0
  | .g202 => t.regs.rdi = c.a.input ∧ t.regs.rcx = c.a.q.event 0 ∧ t.regs.rax = c.a.q.event 24
  | .g203 => t.regs.rdi = c.a.input ∧ t.regs.rcx = c.a.q.event 0
  | .g205 => t.regs.rcx = c.a.q.event 0 ∧ t.regs.rax = c.a.q.event 32
  | .g206 => t.regs.rcx = c.a.q.event 0 ∧ t.regs.rax = c.a.q.event 32
  | .g208 => True
  | .g210 => t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rcx = c.a.q.event 0 ∧ t.regs.r8 = c.a.q.event 8
  | .g211 => t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rcx = c.a.q.event 0
  | .g212 => t.regs.rdi = c.a.input ∧ t.regs.rdx = c.a.state ∧ t.regs.rcx = c.a.q.event 0
  | .g214 => t.regs.rdi = c.a.input ∧ t.regs.rcx = c.a.q.event 0
  | .g215 => t.regs.rdi = c.a.input ∧ t.regs.rcx = c.a.q.event 0
  | .g217 => t.regs.rdi = c.a.input ∧ t.regs.rcx = c.a.q.event 0 ∧ t.regs.rax = c.a.q.event 56
  | .g219 => t.regs.rdi = c.a.input
  | .bad => True
  | .ok => True
  | .address => t.regs.rdi = c.a.input

def saved (x : Cpu) := (x.regs.rbx,x.regs.rbp,x.regs.r12,x.regs.r13,x.regs.r14,x.regs.r15,
  VarintLength.X86_64.ambient x)

structure Fixed (c : Call) (s x t : Cpu) : Prop where
  active : t.ms = none
  stack : t.regs.rsp = c.frame
  keep : saved t = saved x
  memory : t.mem = x.mem
  loaded : ImageLoaded c.base t.mem
  inputs : Inputs c.a (read t.mem) t.mem.read
  same : t.mem = s.mem

structure AtGate (c : Call) (s x t : Cpu) (g : Gate) : Prop where
  fixed : Fixed c s x t
  pc : t.rip = locate c g
  values : registers c t g

end Libp2p.CheckEvent.X86_64
