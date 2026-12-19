import Models.CheckEventARM64Entry

namespace Libp2p.CheckEvent.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

def locate (c : Call) : Gate → Word
  | .g0 => c.base+8
  | .g2 => c.base+20
  | .g4 => c.base+32
  | .g5 => c.base+40
  | .g7 => c.base+52
  | .g9 => c.base+56
  | .g10 => c.base+64
  | .g11 => c.base+72
  | .g13 => c.base+76
  | .g14 => c.base+84
  | .g16 => c.base+88
  | .g17 => c.base+96
  | .g18 => c.base+104
  | .g20 => c.base+108
  | .g21 => c.base+116
  | .g22 => c.base+124
  | .g24 => c.base+144
  | .g26 => c.base+156
  | .g28 => c.base+160
  | .g29 => c.base+168
  | .g30 => c.base+176
  | .g32 => c.base+180
  | .g33 => c.base+188
  | .g34 => c.base+196
  | .g36 => c.base+200
  | .g37 => c.base+208
  | .g38 => c.base+216
  | .g40 => c.base+228
  | .g42 => c.base+240
  | .g43 => c.base+248
  | .g46 => c.base+260
  | .g48 => c.base+264
  | .g49 => c.base+272
  | .g51 => c.base+276
  | .g52 => c.base+284
  | .g53 => c.base+292
  | .g55 => c.base+304
  | .g56 => c.base+312
  | .g59 _ _ => c.base+320
  | .g60 _ _ => c.base+328
  | .g62 _ _ => c.base+340
  | .g63 _ _ => c.base+348
  | .g65 _ _ _ _ => c.base+352
  | .g67 _ _ _ _ => c.base+364
  | .g70 _ _ => c.base+380
  | .g74 => c.base+400
  | .g76 => c.base+404
  | .g77 => c.base+412
  | .g78 => c.base+420
  | .g81 => c.base+436
  | .g83 => c.base+440
  | .g84 => c.base+448
  | .g86 => c.base+452
  | .g87 => c.base+460
  | .g89 => c.base+464
  | .g90 => c.base+472
  | .g92 => c.base+484
  | .g93 => c.base+492
  | .g95 => c.base+504
  | .g97 => c.base+508
  | .g98 => c.base+516
  | .g100 => c.base+528
  | .g101 => c.base+536
  | .g103 => c.base+548
  | .g105 => c.base+552
  | .g106 => c.base+560
  | .g107 => c.base+568
  | .g109 => c.base+580
  | .g110 => c.base+588
  | .g112 => c.base+600
  | .g113 => c.base+608
  | .g115 => c.base+620
  | .g120 => c.base+644
  | .g121 => c.base+652
  | .g123 => c.base+656
  | .g124 => c.base+664
  | .g125 => c.base+672
  | .g127 => c.base+684
  | .g128 => c.base+692
  | .g130 => c.base+696
  | .g131 => c.base+704
  | .g132 => c.base+712
  | .g134 => c.base+724
  | .g135 => c.base+732
  | .g137 => c.base+736
  | .g138 => c.base+744
  | .g139 => c.base+752
  | .g141 => c.base+756
  | .g142 => c.base+764
  | .g143 => c.base+772
  | .g145 => c.base+784
  | .g146 => c.base+792
  | .g148 => c.base+804
  | .g150 => c.base+808
  | .g151 => c.base+816
  | .g152 => c.base+824
  | .g154 => c.base+836
  | .g155 => c.base+844
  | .g158 => c.base+856
  | .g160 => c.base+868
  | .g161 => c.base+876
  | .g163 => c.base+888
  | .g165 => c.base+892
  | .g166 => c.base+900
  | .g168 => c.base+912
  | .g169 => c.base+920
  | .g171 => c.base+932
  | .g173 => c.base+936
  | .g174 => c.base+944
  | .g175 => c.base+952
  | .g177 => c.base+964
  | .g178 => c.base+972
  | .g180 => c.base+984
  | .g185 => c.base+1008
  | .g186 => c.base+1016
  | .g190 => c.base+1036
  | .g191 => c.base+1044
  | .g195 => c.base+1064
  | .g196 => c.base+1072
  | .g198 => c.base+1076
  | .g199 => c.base+1084
  | .g200 => c.base+1092
  | .g202 => c.base+1104
  | .g203 => c.base+1112
  | .g205 => c.base+1124
  | .g206 => c.base+1132
  | .g208 => c.base+1144
  | .g210 => c.base+1148
  | .g211 => c.base+1156
  | .g212 => c.base+1164
  | .g214 => c.base+1176
  | .g215 => c.base+1192
  | .g217 => c.base+1208
  | .g219 => c.base+1220
  | .bad => c.base+1224
  | .ok => c.base+1232
  | .address => c.base+1240

def events (c : Call) : Gate → List Observation
  | .g0 => [(c.base+8,[.read (c.a.bound) 8]), (c.base+12,[]), (c.base+16,[])]
  | .g2 => [(c.base+20,[.read (c.a.input + word 0) 8]), (c.base+24,[]), (c.base+28,[])]
  | .g4 => [(c.base+32,[]), (c.base+36,[])]
  | .g5 => [(c.base+40,[]), (c.base+44,[]), (c.base+48,[])]
  | .g7 => [(c.base+52,[.read (c.a.input + word 8) 8])]
  | .g9 => [(c.base+56,[]), (c.base+60,[])]
  | .g10 => [(c.base+64,[]), (c.base+68,[])]
  | .g11 => [(c.base+72,[])]
  | .g13 => [(c.base+76,[]), (c.base+80,[])]
  | .g14 => [(c.base+84,[])]
  | .g16 => [(c.base+88,[]), (c.base+92,[])]
  | .g17 => [(c.base+96,[]), (c.base+100,[])]
  | .g18 => [(c.base+104,[])]
  | .g20 => [(c.base+108,[]), (c.base+112,[])]
  | .g21 => [(c.base+116,[]), (c.base+120,[])]
  | .g22 => [(c.base+124,[.read (c.a.input + word 24) 8]), (c.base+128,[]), (c.base+132,[]), (c.base+136,[]), (c.base+140,[])]
  | .g24 => [(c.base+144,[]), (c.base+148,[]), (c.base+152,[])]
  | .g26 => [(c.base+156,[])]
  | .g28 => [(c.base+160,[]), (c.base+164,[])]
  | .g29 => [(c.base+168,[]), (c.base+172,[])]
  | .g30 => [(c.base+176,[])]
  | .g32 => [(c.base+180,[]), (c.base+184,[])]
  | .g33 => [(c.base+188,[]), (c.base+192,[])]
  | .g34 => [(c.base+196,[])]
  | .g36 => [(c.base+200,[]), (c.base+204,[])]
  | .g37 => [(c.base+208,[]), (c.base+212,[])]
  | .g38 => [(c.base+216,[.read (c.a.input + word 56) 8]), (c.base+220,[]), (c.base+224,[])]
  | .g40 => [(c.base+228,[.read (c.a.input + word 112) 8]), (c.base+232,[]), (c.base+236,[])]
  | .g42 => [(c.base+240,[]), (c.base+244,[])]
  | .g43 => [(c.base+248,[.read (c.a.state + word 1520) 8]), (c.base+252,[]), (c.base+256,[])]
  | .g46 => [(c.base+260,[])]
  | .g48 => [(c.base+264,[]), (c.base+268,[])]
  | .g49 => [(c.base+272,[])]
  | .g51 => [(c.base+276,[]), (c.base+280,[])]
  | .g52 => [(c.base+284,[]), (c.base+288,[])]
  | .g53 => [(c.base+292,[.read (c.a.input + word 32) 8]), (c.base+296,[]), (c.base+300,[])]
  | .g55 => [(c.base+304,[]), (c.base+308,[])]
  | .g56 => [(c.base+312,[]), (c.base+316,[])]
  | .g59 _ _ => [(c.base+320,[]), (c.base+324,[])]
  | .g60 off _ => [(c.base+328,[.read (c.a.input + word off) 8]), (c.base+332,[]), (c.base+336,[])]
  | .g62 _ _ => [(c.base+340,[]), (c.base+344,[])]
  | .g63 _ _ => [(c.base+348,[])]
  | .g65 _ _ pos _ => [(c.base+352,[.read (c.a.input + word pos) 1]), (c.base+356,[]), (c.base+360,[])]
  | .g67 _ _ _ _ => [(c.base+364,[]), (c.base+368,[]), (c.base+372,[]), (c.base+376,[])]
  | .g70 _ _ => [(c.base+380,[]), (c.base+384,[]), (c.base+388,[]), (c.base+392,[]), (c.base+396,[])]
  | .g74 => [(c.base+400,[])]
  | .g76 => [(c.base+404,[]), (c.base+408,[])]
  | .g77 => [(c.base+412,[]), (c.base+416,[])]
  | .g78 => [(c.base+420,[.read (c.a.input + word 24) 8]), (c.base+424,[]), (c.base+428,[]), (c.base+432,[])]
  | .g81 => [(c.base+436,[])]
  | .g83 => [(c.base+440,[]), (c.base+444,[])]
  | .g84 => [(c.base+448,[])]
  | .g86 => [(c.base+452,[]), (c.base+456,[])]
  | .g87 => [(c.base+460,[])]
  | .g89 => [(c.base+464,[]), (c.base+468,[])]
  | .g90 => [(c.base+472,[.read (c.a.input + word 16) 8]), (c.base+476,[]), (c.base+480,[])]
  | .g92 => [(c.base+484,[]), (c.base+488,[])]
  | .g93 => [(c.base+492,[]), (c.base+496,[]), (c.base+500,[])]
  | .g95 => [(c.base+504,[])]
  | .g97 => [(c.base+508,[]), (c.base+512,[])]
  | .g98 => [(c.base+516,[.read (c.a.input + word 16) 8]), (c.base+520,[]), (c.base+524,[])]
  | .g100 => [(c.base+528,[]), (c.base+532,[])]
  | .g101 => [(c.base+536,[]), (c.base+540,[]), (c.base+544,[])]
  | .g103 => [(c.base+548,[])]
  | .g105 => [(c.base+552,[]), (c.base+556,[])]
  | .g106 => [(c.base+560,[]), (c.base+564,[])]
  | .g107 => [(c.base+568,[.read (c.a.input + word 16) 8]), (c.base+572,[]), (c.base+576,[])]
  | .g109 => [(c.base+580,[]), (c.base+584,[])]
  | .g110 => [(c.base+588,[.read (c.a.input + word 56) 8]), (c.base+592,[]), (c.base+596,[])]
  | .g112 => [(c.base+600,[]), (c.base+604,[])]
  | .g113 => [(c.base+608,[]), (c.base+612,[]), (c.base+616,[])]
  | .g115 => [(c.base+620,[]), (c.base+624,[]), (c.base+628,[.read (c.a.state + word 696) 8]), (c.base+632,[.read (c.a.input + word 64) 8]), (c.base+636,[]), (c.base+640,[])]
  | .g120 => [(c.base+644,[]), (c.base+648,[])]
  | .g121 => [(c.base+652,[])]
  | .g123 => [(c.base+656,[]), (c.base+660,[])]
  | .g124 => [(c.base+664,[]), (c.base+668,[])]
  | .g125 => [(c.base+672,[.read (c.a.input + word 24) 8]), (c.base+676,[]), (c.base+680,[])]
  | .g127 => [(c.base+684,[]), (c.base+688,[])]
  | .g128 => [(c.base+692,[])]
  | .g130 => [(c.base+696,[]), (c.base+700,[])]
  | .g131 => [(c.base+704,[]), (c.base+708,[])]
  | .g132 => [(c.base+712,[.read (c.a.input + word 24) 8]), (c.base+716,[]), (c.base+720,[])]
  | .g134 => [(c.base+724,[]), (c.base+728,[])]
  | .g135 => [(c.base+732,[])]
  | .g137 => [(c.base+736,[]), (c.base+740,[])]
  | .g138 => [(c.base+744,[]), (c.base+748,[])]
  | .g139 => [(c.base+752,[])]
  | .g141 => [(c.base+756,[]), (c.base+760,[])]
  | .g142 => [(c.base+764,[]), (c.base+768,[])]
  | .g143 => [(c.base+772,[.read (c.a.input + word 16) 8]), (c.base+776,[]), (c.base+780,[])]
  | .g145 => [(c.base+784,[]), (c.base+788,[])]
  | .g146 => [(c.base+792,[]), (c.base+796,[]), (c.base+800,[])]
  | .g148 => [(c.base+804,[])]
  | .g150 => [(c.base+808,[]), (c.base+812,[])]
  | .g151 => [(c.base+816,[]), (c.base+820,[])]
  | .g152 => [(c.base+824,[.read (c.a.input + word 16) 8]), (c.base+828,[]), (c.base+832,[])]
  | .g154 => [(c.base+836,[]), (c.base+840,[])]
  | .g155 => [(c.base+844,[.read (c.a.state + word 1216) 8]), (c.base+848,[]), (c.base+852,[])]
  | .g158 => [(c.base+856,[.read (c.a.input + word 24) 8]), (c.base+860,[]), (c.base+864,[])]
  | .g160 => [(c.base+868,[]), (c.base+872,[])]
  | .g161 => [(c.base+876,[]), (c.base+880,[]), (c.base+884,[])]
  | .g163 => [(c.base+888,[])]
  | .g165 => [(c.base+892,[]), (c.base+896,[])]
  | .g166 => [(c.base+900,[.read (c.a.input + word 16) 8]), (c.base+904,[]), (c.base+908,[])]
  | .g168 => [(c.base+912,[]), (c.base+916,[])]
  | .g169 => [(c.base+920,[]), (c.base+924,[]), (c.base+928,[])]
  | .g171 => [(c.base+932,[])]
  | .g173 => [(c.base+936,[]), (c.base+940,[])]
  | .g174 => [(c.base+944,[]), (c.base+948,[])]
  | .g175 => [(c.base+952,[.read (c.a.input + word 24) 8]), (c.base+956,[]), (c.base+960,[])]
  | .g177 => [(c.base+964,[]), (c.base+968,[])]
  | .g178 => [(c.base+972,[]), (c.base+976,[]), (c.base+980,[])]
  | .g180 => [(c.base+984,[.read (c.a.state + word 688) 8]), (c.base+988,[]), (c.base+992,[]), (c.base+996,[.read (c.a.input + word 32) 8]), (c.base+1000,[]), (c.base+1004,[])]
  | .g185 => [(c.base+1008,[]), (c.base+1012,[])]
  | .g186 => [(c.base+1016,[]), (c.base+1020,[]), (c.base+1024,[.read (c.a.input + word 40) 8]), (c.base+1028,[]), (c.base+1032,[])]
  | .g190 => [(c.base+1036,[]), (c.base+1040,[])]
  | .g191 => [(c.base+1044,[]), (c.base+1048,[]), (c.base+1052,[.read (c.a.input + word 48) 8]), (c.base+1056,[]), (c.base+1060,[])]
  | .g195 => [(c.base+1064,[]), (c.base+1068,[])]
  | .g196 => [(c.base+1072,[])]
  | .g198 => [(c.base+1076,[]), (c.base+1080,[])]
  | .g199 => [(c.base+1084,[]), (c.base+1088,[])]
  | .g200 => [(c.base+1092,[.read (c.a.input + word 24) 8]), (c.base+1096,[]), (c.base+1100,[])]
  | .g202 => [(c.base+1104,[]), (c.base+1108,[])]
  | .g203 => [(c.base+1112,[.read (c.a.input + word 32) 8]), (c.base+1116,[]), (c.base+1120,[])]
  | .g205 => [(c.base+1124,[]), (c.base+1128,[])]
  | .g206 => [(c.base+1132,[]), (c.base+1136,[]), (c.base+1140,[])]
  | .g208 => [(c.base+1144,[])]
  | .g210 => [(c.base+1148,[]), (c.base+1152,[])]
  | .g211 => [(c.base+1156,[]), (c.base+1160,[])]
  | .g212 => [(c.base+1164,[.read (c.a.state + word 1520) 8]), (c.base+1168,[]), (c.base+1172,[])]
  | .g214 => [(c.base+1176,[]), (c.base+1180,[]), (c.base+1184,[]), (c.base+1188,[])]
  | .g215 => [(c.base+1192,[.read (c.a.input + word 56) 8]), (c.base+1196,[]), (c.base+1200,[]), (c.base+1204,[])]
  | .g217 => [(c.base+1208,[]), (c.base+1212,[]), (c.base+1216,[])]
  | .g219 => [(c.base+1220,[])]
  | _ => []

def registers (c : Call) (t : State) : Gate → Prop
  | .g0 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x1 = c.a.bound ∧ t.readReg64 .x2 = c.a.state
  | .g2 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x5 = c.a.q.extent
  | .g4 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0
  | .g5 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0
  | .g7 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0
  | .g9 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x4 = c.a.q.event 8
  | .g10 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x3 = c.a.q.event 0
  | .g11 => t.readReg64 .x0 = c.a.input
  | .g13 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x4 = c.a.q.event 8
  | .g14 => True
  | .g16 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x4 = c.a.q.event 8
  | .g17 => t.readReg64 .x3 = c.a.q.event 0
  | .g18 => True
  | .g20 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x4 = c.a.q.event 8
  | .g21 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x3 = c.a.q.event 0
  | .g22 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x3 = c.a.q.event 0
  | .g24 => t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x5 = c.a.q.event 24
  | .g26 => True
  | .g28 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x4 = c.a.q.event 8
  | .g29 => t.readReg64 .x3 = c.a.q.event 0
  | .g30 => True
  | .g32 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x4 = c.a.q.event 8
  | .g33 => t.readReg64 .x3 = c.a.q.event 0
  | .g34 => True
  | .g36 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x4 = c.a.q.event 8
  | .g37 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0
  | .g38 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state
  | .g40 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state
  | .g42 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x5 = c.a.q.event 112
  | .g43 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state
  | .g46 => t.readReg64 .x0 = c.a.input
  | .g48 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x4 = c.a.q.event 8
  | .g49 => True
  | .g51 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x4 = c.a.q.event 8
  | .g52 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x3 = c.a.q.event 0
  | .g53 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x3 = c.a.q.event 0
  | .g55 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x5 = c.a.q.event 32
  | .g56 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x5 = c.a.q.event 32
  | .g59 off n => t.readReg64 .x5 = word n ∧ t.readReg64 .x6 = (c.a.q.event 0 - word off) ∧ t.readReg64 .x7 = (c.a.input + word off)
  | .g60 off n => t.readReg64 .x5 = word n ∧ t.readReg64 .x6 = (c.a.q.event 0 - word off) ∧ t.readReg64 .x7 = (c.a.input + word off)
  | .g62 off n => t.readReg64 .x4 = c.a.q.event off ∧ t.readReg64 .x5 = word n ∧ t.readReg64 .x6 = (c.a.q.event 0 - word off) ∧ t.readReg64 .x7 = (c.a.input + word off)
  | .g63 off n => t.readReg64 .x4 = c.a.q.event off ∧ t.readReg64 .x5 = word n ∧ t.readReg64 .x6 = (c.a.q.event 0 - word off) ∧ t.readReg64 .x7 = (c.a.input + word off)
  | .g65 off n pos len => t.readReg64 .x1 = (c.a.input + word pos) ∧ t.readReg64 .x4 = word len ∧ t.readReg64 .x5 = word n ∧ t.readReg64 .x6 = (c.a.q.event 0 - word off) ∧ t.readReg64 .x7 = (c.a.input + word off)
  | .g67 off n pos len => t.readReg64 .x1 = (c.a.input + word pos) ∧ t.readReg64 .x4 = word len ∧ t.readReg64 .x5 = word n ∧ t.readReg64 .x6 = (c.a.q.event 0 - word off) ∧ t.readReg64 .x7 = (c.a.input + word off)
  | .g70 off n => t.readReg64 .x5 = word n ∧ t.readReg64 .x6 = (c.a.q.event 0 - word off) ∧ t.readReg64 .x7 = (c.a.input + word off)
  | .g74 => True
  | .g76 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x4 = c.a.q.event 8
  | .g77 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x3 = c.a.q.event 0
  | .g78 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x3 = c.a.q.event 0
  | .g81 => True
  | .g83 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x4 = c.a.q.event 8
  | .g84 => True
  | .g86 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x4 = c.a.q.event 8
  | .g87 => True
  | .g89 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x4 = c.a.q.event 8
  | .g90 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x3 = c.a.q.event 0
  | .g92 => t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x5 = c.a.q.event 16
  | .g93 => t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x5 = c.a.q.event 16
  | .g95 => True
  | .g97 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x4 = c.a.q.event 8
  | .g98 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x3 = c.a.q.event 0
  | .g100 => t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x5 = c.a.q.event 16
  | .g101 => t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x5 = c.a.q.event 16
  | .g103 => True
  | .g105 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x4 = c.a.q.event 8
  | .g106 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0
  | .g107 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0
  | .g109 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x5 = c.a.q.event 16
  | .g110 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0
  | .g112 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x5 = c.a.q.event 56
  | .g113 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x5 = c.a.q.event 56
  | .g115 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x5 = c.a.q.event 56 ∧ t.readReg64 .x6 = (c.a.q.event 0 - 72#64)
  | .g120 => t.readReg64 .x5 = c.a.q.event 64 ∧ t.readReg64 .x6 = (((c.a.q.event 0 - 72#64) - c.a.q.event 56) &&& 0xfffffffffffffff8#64)
  | .g121 => True
  | .g123 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x4 = c.a.q.event 8
  | .g124 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x3 = c.a.q.event 0
  | .g125 => t.readReg64 .x0 = c.a.input
  | .g127 => t.readReg64 .x5 = c.a.q.event 24
  | .g128 => True
  | .g130 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x4 = c.a.q.event 8
  | .g131 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x3 = c.a.q.event 0
  | .g132 => t.readReg64 .x0 = c.a.input
  | .g134 => t.readReg64 .x5 = c.a.q.event 24
  | .g135 => True
  | .g137 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x4 = c.a.q.event 8
  | .g138 => t.readReg64 .x3 = c.a.q.event 0
  | .g139 => True
  | .g141 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x4 = c.a.q.event 8
  | .g142 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x3 = c.a.q.event 0
  | .g143 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x3 = c.a.q.event 0
  | .g145 => t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x5 = c.a.q.event 16
  | .g146 => t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x5 = c.a.q.event 16
  | .g148 => True
  | .g150 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x4 = c.a.q.event 8
  | .g151 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0
  | .g152 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0
  | .g154 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x5 = c.a.q.event 16
  | .g155 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0
  | .g158 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x3 = c.a.q.event 0
  | .g160 => t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x5 = c.a.q.event 24
  | .g161 => t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x5 = c.a.q.event 24
  | .g163 => True
  | .g165 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x4 = c.a.q.event 8
  | .g166 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x3 = c.a.q.event 0
  | .g168 => t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x5 = c.a.q.event 16
  | .g169 => t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x5 = c.a.q.event 16
  | .g171 => True
  | .g173 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x4 = c.a.q.event 8
  | .g174 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0
  | .g175 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0
  | .g177 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x5 = c.a.q.event 24
  | .g178 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x5 = c.a.q.event 24
  | .g180 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x5 = c.a.q.event 24 ∧ t.readReg64 .x6 = (c.a.q.event 0 - 56#64)
  | .g185 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x5 = c.a.q.event 32 ∧ t.readReg64 .x6 = (((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 0xfffffffffffffff8#64) ∧ t.readReg64 .x7 = c.a.q.state 688
  | .g186 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x5 = c.a.q.event 32 ∧ t.readReg64 .x6 = (((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 0xfffffffffffffff8#64) ∧ t.readReg64 .x7 = c.a.q.state 688
  | .g190 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x5 = c.a.q.event 40 ∧ t.readReg64 .x6 = (((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 0xfffffffffffffff8#64) - c.a.q.event 32) &&& 0xfffffffffffffff8#64) ∧ t.readReg64 .x7 = c.a.q.state 688
  | .g191 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x5 = c.a.q.event 40 ∧ t.readReg64 .x6 = (((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 0xfffffffffffffff8#64) - c.a.q.event 32) &&& 0xfffffffffffffff8#64) ∧ t.readReg64 .x7 = c.a.q.state 688
  | .g195 => t.readReg64 .x5 = c.a.q.event 48 ∧ t.readReg64 .x6 = (((((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 0xfffffffffffffff8#64) - c.a.q.event 32) &&& 0xfffffffffffffff8#64) - c.a.q.event 40) &&& 0xfffffffffffffff8#64)
  | .g196 => True
  | .g198 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x4 = c.a.q.event 8
  | .g199 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x3 = c.a.q.event 0
  | .g200 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x3 = c.a.q.event 0
  | .g202 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x5 = c.a.q.event 24
  | .g203 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x3 = c.a.q.event 0
  | .g205 => t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x5 = c.a.q.event 32
  | .g206 => t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x5 = c.a.q.event 32
  | .g208 => True
  | .g210 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x4 = c.a.q.event 8
  | .g211 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0
  | .g212 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x2 = c.a.state ∧ t.readReg64 .x3 = c.a.q.event 0
  | .g214 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x3 = c.a.q.event 0
  | .g215 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x3 = c.a.q.event 0
  | .g217 => t.readReg64 .x0 = c.a.input ∧ t.readReg64 .x3 = c.a.q.event 0 ∧ t.readReg64 .x5 = c.a.q.event 56
  | .g219 => t.readReg64 .x0 = c.a.input
  | .bad => True
  | .ok => True
  | .address => t.readReg64 .x0 = c.a.input

def kept (x t : State) :=
  ambient t = ambient x ∧ ∀ j : BitVec 5, 18 ≤ j.toNat →
    t.readReg64 (.gpr j) = x.readReg64 (.gpr j)

structure Fixed (c : Call) (s x t : State) : Prop where
  active : t.status = .Running
  stack : t.sp = c.frame
  keep : kept x t
  memory : t.mem = x.mem
  loaded : HasImage c.base t.mem
  inputs : Inputs c.a t.mem.read64 t.mem.read8
  reads : ∀ a, c.readable a → t.mem.canRead a 8 = true
  bytes : ∀ a, c.byteRead a → t.mem.canRead a 1 = true
  same : Same c s t.mem

structure AtGate (c : Call) (s x t : State) (g : Gate) : Prop where
  fixed : Fixed c s x t
  pc : t.pc = locate c g
  values : registers c t g

end Libp2p.CheckEvent.ARM64
