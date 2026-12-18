import Proofs.YamuxEmitARM64Step0
import Proofs.YamuxEmitARM64Step16
import Proofs.YamuxEmitARM64Step32
import Proofs.YamuxEmitARM64Step48
import Proofs.YamuxEmitARM64Step64
import Proofs.YamuxEmitARM64Step80
import Proofs.YamuxEmitARM64Step96
import Proofs.YamuxEmitARM64Step112
import Proofs.YamuxEmitARM64Step128
import Proofs.YamuxEmitARM64Step144
import Proofs.YamuxEmitARM64Step160
import Proofs.YamuxEmitARM64Step176
import Proofs.YamuxEmitARM64Step192

namespace Libp2p.YamuxEmit.ARM64
open Arm64
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

theorem evalScalar (base : Word) (s : State) (i : Fin 208)
    (pc : s.pc = address base (Nat.mul 4 (Fin.val i))) (grant : allowed s i.val) :
    (program base).evalInst instructions[i.val] s = scalar base s i.val := by
  have idx : (i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨ i.val = 11 ∨ i.val = 12 ∨ i.val = 13 ∨ i.val = 14 ∨ i.val = 15) ∨ (i.val = 16 ∨ i.val = 17 ∨ i.val = 18 ∨ i.val = 19 ∨ i.val = 20 ∨ i.val = 21 ∨ i.val = 22 ∨ i.val = 23 ∨ i.val = 24 ∨ i.val = 25 ∨ i.val = 26 ∨ i.val = 27 ∨ i.val = 28 ∨ i.val = 29 ∨ i.val = 30 ∨ i.val = 31) ∨ (i.val = 32 ∨ i.val = 33 ∨ i.val = 34 ∨ i.val = 35 ∨ i.val = 36 ∨ i.val = 37 ∨ i.val = 38 ∨ i.val = 39 ∨ i.val = 40 ∨ i.val = 41 ∨ i.val = 42 ∨ i.val = 43 ∨ i.val = 44 ∨ i.val = 45 ∨ i.val = 46 ∨ i.val = 47) ∨ (i.val = 48 ∨ i.val = 49 ∨ i.val = 50 ∨ i.val = 51 ∨ i.val = 52 ∨ i.val = 53 ∨ i.val = 54 ∨ i.val = 55 ∨ i.val = 56 ∨ i.val = 57 ∨ i.val = 58 ∨ i.val = 59 ∨ i.val = 60 ∨ i.val = 61 ∨ i.val = 62 ∨ i.val = 63) ∨ (i.val = 64 ∨ i.val = 65 ∨ i.val = 66 ∨ i.val = 67 ∨ i.val = 68 ∨ i.val = 69 ∨ i.val = 70 ∨ i.val = 71 ∨ i.val = 72 ∨ i.val = 73 ∨ i.val = 74 ∨ i.val = 75 ∨ i.val = 76 ∨ i.val = 77 ∨ i.val = 78 ∨ i.val = 79) ∨ (i.val = 80 ∨ i.val = 81 ∨ i.val = 82 ∨ i.val = 83 ∨ i.val = 84 ∨ i.val = 85 ∨ i.val = 86 ∨ i.val = 87 ∨ i.val = 88 ∨ i.val = 89 ∨ i.val = 90 ∨ i.val = 91 ∨ i.val = 92 ∨ i.val = 93 ∨ i.val = 94 ∨ i.val = 95) ∨ (i.val = 96 ∨ i.val = 97 ∨ i.val = 98 ∨ i.val = 99 ∨ i.val = 100 ∨ i.val = 101 ∨ i.val = 102 ∨ i.val = 103 ∨ i.val = 104 ∨ i.val = 105 ∨ i.val = 106 ∨ i.val = 107 ∨ i.val = 108 ∨ i.val = 109 ∨ i.val = 110 ∨ i.val = 111) ∨ (i.val = 112 ∨ i.val = 113 ∨ i.val = 114 ∨ i.val = 115 ∨ i.val = 116 ∨ i.val = 117 ∨ i.val = 118 ∨ i.val = 119 ∨ i.val = 120 ∨ i.val = 121 ∨ i.val = 122 ∨ i.val = 123 ∨ i.val = 124 ∨ i.val = 125 ∨ i.val = 126 ∨ i.val = 127) ∨ (i.val = 128 ∨ i.val = 129 ∨ i.val = 130 ∨ i.val = 131 ∨ i.val = 132 ∨ i.val = 133 ∨ i.val = 134 ∨ i.val = 135 ∨ i.val = 136 ∨ i.val = 137 ∨ i.val = 138 ∨ i.val = 139 ∨ i.val = 140 ∨ i.val = 141 ∨ i.val = 142 ∨ i.val = 143) ∨ (i.val = 144 ∨ i.val = 145 ∨ i.val = 146 ∨ i.val = 147 ∨ i.val = 148 ∨ i.val = 149 ∨ i.val = 150 ∨ i.val = 151 ∨ i.val = 152 ∨ i.val = 153 ∨ i.val = 154 ∨ i.val = 155 ∨ i.val = 156 ∨ i.val = 157 ∨ i.val = 158 ∨ i.val = 159) ∨ (i.val = 160 ∨ i.val = 161 ∨ i.val = 162 ∨ i.val = 163 ∨ i.val = 164 ∨ i.val = 165 ∨ i.val = 166 ∨ i.val = 167 ∨ i.val = 168 ∨ i.val = 169 ∨ i.val = 170 ∨ i.val = 171 ∨ i.val = 172 ∨ i.val = 173 ∨ i.val = 174 ∨ i.val = 175) ∨ (i.val = 176 ∨ i.val = 177 ∨ i.val = 178 ∨ i.val = 179 ∨ i.val = 180 ∨ i.val = 181 ∨ i.val = 182 ∨ i.val = 183 ∨ i.val = 184 ∨ i.val = 185 ∨ i.val = 186 ∨ i.val = 187 ∨ i.val = 188 ∨ i.val = 189 ∨ i.val = 190 ∨ i.val = 191) ∨ (i.val = 192 ∨ i.val = 193 ∨ i.val = 194 ∨ i.val = 195 ∨ i.val = 196 ∨ i.val = 197 ∨ i.val = 198 ∨ i.val = 199 ∨ i.val = 200 ∨ i.val = 201 ∨ i.val = 202 ∨ i.val = 203 ∨ i.val = 204 ∨ i.val = 205 ∨ i.val = 206 ∨ i.val = 207) := by
    have hi : i.val < 208 := i.isLt
    omega
  rcases idx with h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact evalScalar0 base s i h pc grant
  · exact evalScalar16 base s i h pc grant
  · exact evalScalar32 base s i h pc grant
  · exact evalScalar48 base s i h pc grant
  · exact evalScalar64 base s i h pc grant
  · exact evalScalar80 base s i h pc grant
  · exact evalScalar96 base s i h pc grant
  · exact evalScalar112 base s i h pc grant
  · exact evalScalar128 base s i h pc grant
  · exact evalScalar144 base s i h pc grant
  · exact evalScalar160 base s i h pc grant
  · exact evalScalar176 base s i h pc grant
  · exact evalScalar192 base s i h pc grant

end Libp2p.YamuxEmit.ARM64
