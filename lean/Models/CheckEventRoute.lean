import Reference.CheckEventValidation

namespace Libp2p.CheckEvent

/-- A basic block starts at the numbered check. Loop indices are byte offsets
    and remaining counts. The trace is shared across the three ISA proofs. -/
inductive Gate where
  | g0
  | g2
  | g4
  | g5
  | g7
  | g9
  | g10
  | g11
  | g13
  | g14
  | g16
  | g17
  | g18
  | g20
  | g21
  | g22
  | g24
  | g26
  | g28
  | g29
  | g30
  | g32
  | g33
  | g34
  | g36
  | g37
  | g38
  | g40
  | g42
  | g43
  | g46
  | g48
  | g49
  | g51
  | g52
  | g53
  | g55
  | g56
  | g59 (off n : Nat)
  | g60 (off n : Nat)
  | g62 (off n : Nat)
  | g63 (off n : Nat)
  | g65 (off n pos len : Nat)
  | g67 (off n pos len : Nat)
  | g70 (off n : Nat)
  | g74
  | g76
  | g77
  | g78
  | g81
  | g83
  | g84
  | g86
  | g87
  | g89
  | g90
  | g92
  | g93
  | g95
  | g97
  | g98
  | g100
  | g101
  | g103
  | g105
  | g106
  | g107
  | g109
  | g110
  | g112
  | g113
  | g115
  | g120
  | g121
  | g123
  | g124
  | g125
  | g127
  | g128
  | g130
  | g131
  | g132
  | g134
  | g135
  | g137
  | g138
  | g139
  | g141
  | g142
  | g143
  | g145
  | g146
  | g148
  | g150
  | g151
  | g152
  | g154
  | g155
  | g158
  | g160
  | g161
  | g163
  | g165
  | g166
  | g168
  | g169
  | g171
  | g173
  | g174
  | g175
  | g177
  | g178
  | g180
  | g185
  | g186
  | g190
  | g191
  | g195
  | g196
  | g198
  | g199
  | g200
  | g202
  | g203
  | g205
  | g206
  | g208
  | g210
  | g211
  | g212
  | g214
  | g215
  | g217
  | g219
  | bad
  | ok
  | address

def finish : Verdict → Gate
  | .accept => .ok
  | .reject => .bad
  | .checkAddress => .address

def enabled (q : Input) : Gate → Prop
  | .bad | .ok | .address => False
  | .g2 => 8 ≤ q.extent.toNat
  | .g7 => 16 ≤ q.extent.toNat
  | .g22 => 32 ≤ q.extent.toNat
  | .g38 => 64 ≤ q.extent.toNat
  | .g40 => 120 ≤ q.extent.toNat
  | .g53 => 40 ≤ q.extent.toNat
  | .g60 off _ => off + 8 ≤ q.extent.toNat ∧ off % 8 = 0
  | .g65 _ _ pos _ => pos < q.extent.toNat
  | .g67 _ _ _ len => 0 < len
  | .g70 _ n => 0 < n
  | .g78 => 32 ≤ q.extent.toNat
  | .g90 => 24 ≤ q.extent.toNat
  | .g98 => 24 ≤ q.extent.toNat
  | .g107 => 24 ≤ q.extent.toNat
  | .g110 => 64 ≤ q.extent.toNat
  | .g115 => 72 ≤ q.extent.toNat
  | .g125 => 32 ≤ q.extent.toNat
  | .g132 => 32 ≤ q.extent.toNat
  | .g143 => 24 ≤ q.extent.toNat
  | .g152 => 24 ≤ q.extent.toNat
  | .g158 => 32 ≤ q.extent.toNat
  | .g166 => 24 ≤ q.extent.toNat
  | .g175 => 32 ≤ q.extent.toNat
  | .g180 => 40 ≤ q.extent.toNat
  | .g186 => 48 ≤ q.extent.toNat
  | .g191 => 56 ≤ q.extent.toNat
  | .g200 => 32 ≤ q.extent.toNat
  | .g203 => 40 ≤ q.extent.toNat
  | .g215 => 64 ≤ q.extent.toNat
  | _ => True

def following (q : Input) : Gate → Gate
  | .g0 => if q.extent < 16#64 then .bad else .g2
  | .g2 => if q.extent < q.event 0 then .bad else .g4
  | .g4 => if q.event 0 < 24#64 then .bad else .g5
  | .g5 => if (q.event 0 &&& 7#64) ≠ 0#64 then .bad else .g7
  | .g7 => .g9
  | .g9 => if q.event 8 ≠ 1#64 then .g13 else .g10
  | .g10 => if q.event 0 < 56#64 then .bad else .g11
  | .g11 => .address
  | .g13 => if q.event 8 ≠ 2#64 then .g16 else .g14
  | .g14 => .ok
  | .g16 => if q.event 8 ≠ 3#64 then .g20 else .g17
  | .g17 => if q.event 0 < 32#64 then .bad else .g18
  | .g18 => .ok
  | .g20 => if q.event 8 ≠ 4#64 then .g28 else .g21
  | .g21 => if q.event 0 < 32#64 then .bad else .g22
  | .g22 => if q.event 24 ≥ 65537#64 then .bad else .g24
  | .g24 => if (q.event 0 - 32#64) < q.event 24 then .bad else .g26
  | .g26 => .ok
  | .g28 => if q.event 8 ≠ 5#64 then .g32 else .g29
  | .g29 => if q.event 0 < 32#64 then .bad else .g30
  | .g30 => .ok
  | .g32 => if q.event 8 ≠ 6#64 then .g36 else .g33
  | .g33 => if q.event 0 < 32#64 then .bad else .g34
  | .g34 => .ok
  | .g36 => if q.event 8 ≠ 7#64 then .g48 else .g37
  | .g37 => if q.event 0 < 128#64 then .bad else .g38
  | .g38 => if q.event 56 ≥ 49#64 then .bad else .g40
  | .g40 => if q.event 112 ≥ 2#64 then .bad else .g42
  | .g42 => if q.event 112 = 0#64 then .g46 else .g43
  | .g43 => if q.state 1520 = 0#64 then .bad else .g46
  | .g46 => .address
  | .g48 => if q.event 8 ≠ 8#64 then .g51 else .g49
  | .g49 => .ok
  | .g51 => if q.event 8 ≠ 9#64 then .g76 else .g52
  | .g52 => if q.event 0 < 40#64 then .bad else .g53
  | .g53 => if q.event 32 < 1#64 then .bad else .g55
  | .g55 => if q.event 32 ≥ 5#64 then .bad else .g56
  | .g56 => .g59 40 (q.field 32)
  | .g59 off n => if (q.event 0 - word off) < 136#64 then .bad else .g60 off n
  | .g60 off n => if q.event off < 1#64 then .bad else .g62 off n
  | .g62 off n => if q.event off ≥ 129#64 then .bad else .g63 off n
  | .g63 off n => .g65 off n (off+8) (q.field off)
  | .g65 off n pos len => if (q.octet pos).setWidth 64 = 10#64 then .bad else .g67 off n pos len
  | .g67 off n pos len => if (word len - 1#64) ≠ 0#64 then .g65 off n (pos+1) (len-1) else .g70 off n
  | .g70 off n => if (word n - 1#64) ≠ 0#64 then .g59 (off+136) (n-1) else .g74
  | .g74 => .ok
  | .g76 => if q.event 8 ≠ 10#64 then .g83 else .g77
  | .g77 => if q.event 0 < 32#64 then .bad else .g78
  | .g78 => if (q.event 0 - 32#64) < q.event 24 then .bad else .g81
  | .g81 => .ok
  | .g83 => if q.event 8 ≠ 11#64 then .g86 else .g84
  | .g84 => .ok
  | .g86 => if q.event 8 ≠ 12#64 then .g89 else .g87
  | .g87 => .ok
  | .g89 => if q.event 8 ≠ 13#64 then .g97 else .g90
  | .g90 => if q.event 16 < 1#64 then .bad else .g92
  | .g92 => if q.event 16 ≥ 257#64 then .bad else .g93
  | .g93 => if (q.event 0 - 24#64) < q.event 16 then .bad else .g95
  | .g95 => .ok
  | .g97 => if q.event 8 ≠ 14#64 then .g105 else .g98
  | .g98 => if q.event 16 < 1#64 then .bad else .g100
  | .g100 => if q.event 16 ≥ 257#64 then .bad else .g101
  | .g101 => if (q.event 0 - 24#64) < q.event 16 then .bad else .g103
  | .g103 => .ok
  | .g105 => if q.event 8 ≠ 15#64 then .g123 else .g106
  | .g106 => if q.event 0 < 72#64 then .bad else .g107
  | .g107 => if q.event 16 < 1#64 then .bad else .g109
  | .g109 => if q.event 16 ≥ 33#64 then .bad else .g110
  | .g110 => if q.event 56 < 1#64 then .bad else .g112
  | .g112 => if q.event 56 ≥ 257#64 then .bad else .g113
  | .g113 => if (q.event 0 - 72#64) < q.event 56 then .bad else .g115
  | .g115 => if q.state 696 < q.event 64 then .bad else .g120
  | .g120 => if (((q.event 0 - 72#64) - q.event 56) &&& 18446744073709551608#64) < q.event 64 then .bad else .g121
  | .g121 => .ok
  | .g123 => if q.event 8 ≠ 16#64 then .g130 else .g124
  | .g124 => if q.event 0 < 64#64 then .bad else .g125
  | .g125 => if q.event 24 < 1#64 then .bad else .g127
  | .g127 => if q.event 24 ≥ 33#64 then .bad else .g128
  | .g128 => .ok
  | .g130 => if q.event 8 ≠ 17#64 then .g137 else .g131
  | .g131 => if q.event 0 < 32#64 then .bad else .g132
  | .g132 => if q.event 24 < 1#64 then .bad else .g134
  | .g134 => if q.event 24 ≥ 4#64 then .bad else .g135
  | .g135 => .ok
  | .g137 => if q.event 8 ≠ 18#64 then .g141 else .g138
  | .g138 => if q.event 0 < 32#64 then .bad else .g139
  | .g139 => .ok
  | .g141 => if q.event 8 ≠ 19#64 then .g150 else .g142
  | .g142 => if q.event 0 < 160#64 then .bad else .g143
  | .g143 => if q.event 16 < 1#64 then .bad else .g145
  | .g145 => if q.event 16 ≥ 257#64 then .bad else .g146
  | .g146 => if (q.event 0 - 160#64) < q.event 16 then .bad else .g148
  | .g148 => .ok
  | .g150 => if q.event 8 ≠ 20#64 then .g165 else .g151
  | .g151 => if q.event 0 < 32#64 then .bad else .g152
  | .g152 => if q.event 16 ≥ 4#64 then .bad else .g154
  | .g154 => if q.event 16 = 0#64 then .g158 else .g155
  | .g155 => if q.state 1216 = 0#64 then .bad else .g158
  | .g158 => if q.event 24 < 1#64 then .bad else .g160
  | .g160 => if q.event 24 ≥ 257#64 then .bad else .g161
  | .g161 => if (q.event 0 - 32#64) < q.event 24 then .bad else .g163
  | .g163 => .ok
  | .g165 => if q.event 8 ≠ 21#64 then .g173 else .g166
  | .g166 => if q.event 16 < 1#64 then .bad else .g168
  | .g168 => if q.event 16 ≥ 257#64 then .bad else .g169
  | .g169 => if (q.event 0 - 24#64) < q.event 16 then .bad else .g171
  | .g171 => .ok
  | .g173 => if q.event 8 ≠ 22#64 then .g198 else .g174
  | .g174 => if q.event 0 < 56#64 then .bad else .g175
  | .g175 => if q.event 24 < 1#64 then .bad else .g177
  | .g177 => if q.event 24 ≥ 257#64 then .bad else .g178
  | .g178 => if (q.event 0 - 56#64) < q.event 24 then .bad else .g180
  | .g180 => if q.state 688 < q.event 32 then .bad else .g185
  | .g185 => if (((q.event 0 - 56#64) - q.event 24) &&& 18446744073709551608#64) < q.event 32 then .bad else .g186
  | .g186 => if q.state 688 < q.event 40 then .bad else .g190
  | .g190 => if (((((q.event 0 - 56#64) - q.event 24) &&& 18446744073709551608#64) - q.event 32) &&& 18446744073709551608#64) < q.event 40 then .bad else .g191
  | .g191 => if q.state 688 < q.event 48 then .bad else .g195
  | .g195 => if (((((((q.event 0 - 56#64) - q.event 24) &&& 18446744073709551608#64) - q.event 32) &&& 18446744073709551608#64) - q.event 40) &&& 18446744073709551608#64) < q.event 48 then .bad else .g196
  | .g196 => .ok
  | .g198 => if q.event 8 ≠ 23#64 then .g210 else .g199
  | .g199 => if q.event 0 < 40#64 then .bad else .g200
  | .g200 => if q.event 24 < 1#64 then .bad else .g202
  | .g202 => if q.event 24 ≥ 3#64 then .bad else .g203
  | .g203 => if q.event 32 < 1#64 then .bad else .g205
  | .g205 => if q.event 32 ≥ 257#64 then .bad else .g206
  | .g206 => if (q.event 0 - 40#64) < q.event 32 then .bad else .g208
  | .g208 => .ok
  | .g210 => if q.event 8 ≠ 24#64 then .bad else .g211
  | .g211 => if q.event 0 < 64#64 then .bad else .g212
  | .g212 => if q.state 1520 = 0#64 then .bad else .g214
  | .g214 => if q.event 0 ≥ 65601#64 then .bad else .g215
  | .g215 => if q.event 56 ≥ 65536#64 then .bad else .g217
  | .g217 => if (q.event 0 - 64#64) < q.event 56 then .bad else .g219
  | .g219 => .address
  | g => g

structure Edge (q : Input) (a b : Gate) : Prop where
  safe : enabled q a
  next : following q a = b

inductive Walk (q : Input) : Gate → List Gate → Gate → Prop
  | done (a) : Walk q a [] a
  | more {a b c xs} (step : Edge q a b) (rest : Walk q b xs c) :
      Walk q a (a::xs) c

end Libp2p.CheckEvent
