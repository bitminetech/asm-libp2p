import Models.YamuxEmitRISCV64
import Requirements.YamuxEmit
noncomputable section
namespace Libp2p.YamuxEmit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def event (base : Address) (i : Fin 337) (data : Option (Address × Nat) := none) : Observation :=
  let pc := sitePC base i
  ⟨pc, granulesAt pc (siteAt i).encoding, data⟩

inductive Segment (base stop : BitVec 64) : Machine → List Observation → Machine → Prop
  | done (state : Machine) : Segment base stop state [] state
  | next {before after final : Machine} {tail : List Observation} (site : Site)
      (beforeReturn : before.regs.get? .PC ≠ some stop)
      (inImage : site ∈ sites) (atPC : before.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
      (fetched : (LeanRV64D.Functions.fetch ()).run before = .ok (Encoding.fetchResult site.encoding) before)
      (decoded : site.encoding.decode.run before = .ok site.instr before)
      (retired : (retireDecoded site.encoding.width site.instr).run before = .ok true after)
      (rest : Segment base stop after tail final) :
      Segment base stop before (observe base site before :: tail) final

def yamux_headerBase (b : Word) := b-304
def chunk_takeBase (b : Word) := b-176

def resume (b : Word) : Op → Word
  | .resetCall => b+192
  | .openCall => b+408
  | .updateCall => b+628
  | .takeCall _ _ => b+856
  | .writeCall _ _ => b+928
  | .closeCall => b+1144
  | _ => b

def code (q : Request) : Edge → List (Fin 337)
  | ⟨.start, _⟩ => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26]
  | ⟨.normal, _⟩ => [27, 28]
  | ⟨.resetFull, _⟩ => [27, 28, 29, 30, 31]
  | ⟨.resetCall, _⟩ => [27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47]
  | ⟨.resetDone, _⟩ => [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76]
  | ⟨.ready, _⟩ => [77, 78]
  | ⟨.openFull, _⟩ => [77, 78, 79, 80, 81]
  | ⟨.openCall, s⟩ => [77, 78, 79, 80, 81, 82, 83, 84, 85] ++ (if bit s.flags 4 then [86] else []) ++
    [87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101]
  | ⟨.ack, _⟩ => [102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134]
  | ⟨.synOnly, _⟩ => [102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 134]
  | ⟨.small, _⟩ => [135, 136, 137]
  | ⟨.updateFull, _⟩ => [135, 136, 137, 138, 139, 140]
  | ⟨.updateCall, _⟩ => [135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156]
  | ⟨.updateDone, _⟩ => [157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188]
  | ⟨.empty, _⟩ => [189, 190, 191]
  | ⟨.stalled _ _, _⟩ => [189, 190, 191, 192, 193]
  | ⟨.dataFull _ _, _⟩ => [189, 190, 191, 192, 193, 194, 195, 196]
  | ⟨.takeCall _ _, s⟩ => [189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199] ++ (if s.credit < s.room q - 12 then [] else [200]) ++
    [201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213]
  | ⟨.writeCall _ _, _⟩ => [214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231]
  | ⟨.advance _ _, _⟩ => [232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262]
  | ⟨.noFin, _⟩ => [263, 264]
  | ⟨.finSent, _⟩ => [263, 264, 265, 266]
  | ⟨.closeFull, _⟩ => [263, 264, 265, 266, 267, 268, 269]
  | ⟨.closeCall, _⟩ => [263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285]
  | ⟨.closeDone, _⟩ => [286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310, 311, 312, 313]
  | ⟨.both, _⟩ => [314, 315, 316, 317]
  | ⟨.one, _⟩ => [314, 315, 316]
  | ⟨.leave, _⟩ => [318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336]

def observation (b base stack arg dst receipt : Word) (q : Request) (s : Cursor) (site : Fin 337) : Observation :=
  let stream := base+word q.slot
  let conn := base+word q.conn
  let pos := dst+s.pos q
  let access := match site.val with
    | 1 => some (stack,8)
    | 2 => some (stack+8,8)
    | 3 => some (stack+16,8)
    | 4 => some (stack+24,8)
    | 5 => some (stack+32,8)
    | 6 => some (stack+40,8)
    | 7 => some (stack+48,8)
    | 8 => some (stack+56,8)
    | 9 => some (stack+64,8)
    | 10 => some (stack+72,8)
    | 11 => some (stack+80,8)
    | 12 => some (stack+88,8)
    | 13 => some (stack+96,8)
    | 16 => some (arg,8)
    | 17 => some (arg+8,8)
    | 18 => some (arg+16,8)
    | 19 => some (arg+24,8)
    | 25 => some (stream+24,8)
    | 26 => some (stream+16,8)
    | 37 => some (stack+112,8)
    | 38 => some (stack+120,8)
    | 39 => some (stack+128,8)
    | 40 => some (stack+136,8)
    | 41 => some (stack+160,8)
    | 48 => some (stack+160,8)
    | 49 => some (stack+144,1)
    | 50 => some (pos,1)
    | 51 => some (stack+145,1)
    | 52 => some (pos+1,1)
    | 53 => some (stack+146,1)
    | 54 => some (pos+2,1)
    | 55 => some (stack+147,1)
    | 56 => some (pos+3,1)
    | 57 => some (stack+148,1)
    | 58 => some (pos+4,1)
    | 59 => some (stack+149,1)
    | 60 => some (pos+5,1)
    | 61 => some (stack+150,1)
    | 62 => some (pos+6,1)
    | 63 => some (stack+151,1)
    | 64 => some (pos+7,1)
    | 65 => some (stack+152,1)
    | 66 => some (pos+8,1)
    | 67 => some (stack+153,1)
    | 68 => some (pos+9,1)
    | 69 => some (stack+154,1)
    | 70 => some (pos+10,1)
    | 71 => some (stack+155,1)
    | 72 => some (pos+11,1)
    | 91 => some (stack+112,8)
    | 92 => some (stack+120,8)
    | 93 => some (stack+128,8)
    | 94 => some (stack+136,8)
    | 95 => some (stack+160,8)
    | 102 => some (stack+160,8)
    | 103 => some (stack+144,1)
    | 104 => some (pos,1)
    | 105 => some (stack+145,1)
    | 106 => some (pos+1,1)
    | 107 => some (stack+146,1)
    | 108 => some (pos+2,1)
    | 109 => some (stack+147,1)
    | 110 => some (pos+3,1)
    | 111 => some (stack+148,1)
    | 112 => some (pos+4,1)
    | 113 => some (stack+149,1)
    | 114 => some (pos+5,1)
    | 115 => some (stack+150,1)
    | 116 => some (pos+6,1)
    | 117 => some (stack+151,1)
    | 118 => some (pos+7,1)
    | 119 => some (stack+152,1)
    | 120 => some (pos+8,1)
    | 121 => some (stack+153,1)
    | 122 => some (pos+9,1)
    | 123 => some (stack+154,1)
    | 124 => some (pos+10,1)
    | 125 => some (stack+155,1)
    | 126 => some (pos+11,1)
    | 131 => some (conn+1536,8)
    | 133 => some (conn+1536,8)
    | 135 => some (stream+80,8)
    | 146 => some (stack+112,8)
    | 147 => some (stack+120,8)
    | 148 => some (stack+128,8)
    | 149 => some (stack+136,8)
    | 150 => some (stack+160,8)
    | 157 => some (stack+160,8)
    | 158 => some (stack+144,1)
    | 159 => some (pos,1)
    | 160 => some (stack+145,1)
    | 161 => some (pos+1,1)
    | 162 => some (stack+146,1)
    | 163 => some (pos+2,1)
    | 164 => some (stack+147,1)
    | 165 => some (pos+3,1)
    | 166 => some (stack+148,1)
    | 167 => some (pos+4,1)
    | 168 => some (stack+149,1)
    | 169 => some (pos+5,1)
    | 170 => some (stack+150,1)
    | 171 => some (pos+6,1)
    | 172 => some (stack+151,1)
    | 173 => some (pos+7,1)
    | 174 => some (stack+152,1)
    | 175 => some (pos+8,1)
    | 176 => some (stack+153,1)
    | 177 => some (pos+9,1)
    | 178 => some (stack+154,1)
    | 179 => some (pos+10,1)
    | 180 => some (stack+155,1)
    | 181 => some (pos+11,1)
    | 184 => some (stream+80,8)
    | 185 => some (stream+72,8)
    | 187 => some (stream+72,8)
    | 188 => some (stream+80,8)
    | 189 => some (stream+88,8)
    | 192 => some (stream+64,8)
    | 203 => some (stream+88,8)
    | 206 => some (stack+112,8)
    | 207 => some (stack+120,8)
    | 208 => some (stack+128,8)
    | 209 => some (stack+136,8)
    | 214 => some (stack+120,8)
    | 221 => some (stack+112,8)
    | 222 => some (stack+120,8)
    | 223 => some (stack+128,8)
    | 224 => some (stack+136,8)
    | 225 => some (stack+160,8)
    | 232 => some (stack+160,8)
    | 233 => some (stack+144,1)
    | 234 => some (pos,1)
    | 235 => some (stack+145,1)
    | 236 => some (pos+1,1)
    | 237 => some (stack+146,1)
    | 238 => some (pos+2,1)
    | 239 => some (stack+147,1)
    | 240 => some (pos+3,1)
    | 241 => some (stack+148,1)
    | 242 => some (pos+4,1)
    | 243 => some (stack+149,1)
    | 244 => some (pos+5,1)
    | 245 => some (stack+150,1)
    | 246 => some (pos+6,1)
    | 247 => some (stack+151,1)
    | 248 => some (pos+7,1)
    | 249 => some (stack+152,1)
    | 250 => some (pos+8,1)
    | 251 => some (stack+153,1)
    | 252 => some (pos+9,1)
    | 253 => some (stack+154,1)
    | 254 => some (pos+10,1)
    | 255 => some (stack+155,1)
    | 256 => some (pos+11,1)
    | 259 => some (stream+64,8)
    | 261 => some (stream+64,8)
    | 275 => some (stack+112,8)
    | 276 => some (stack+120,8)
    | 277 => some (stack+128,8)
    | 278 => some (stack+136,8)
    | 279 => some (stack+160,8)
    | 286 => some (stack+160,8)
    | 287 => some (stack+144,1)
    | 288 => some (pos,1)
    | 289 => some (stack+145,1)
    | 290 => some (pos+1,1)
    | 291 => some (stack+146,1)
    | 292 => some (pos+2,1)
    | 293 => some (stack+147,1)
    | 294 => some (pos+3,1)
    | 295 => some (stack+148,1)
    | 296 => some (pos+4,1)
    | 297 => some (stack+149,1)
    | 298 => some (pos+5,1)
    | 299 => some (stack+150,1)
    | 300 => some (pos+6,1)
    | 301 => some (stack+151,1)
    | 302 => some (pos+7,1)
    | 303 => some (stack+152,1)
    | 304 => some (pos+8,1)
    | 305 => some (stack+153,1)
    | 306 => some (pos+9,1)
    | 307 => some (stack+154,1)
    | 308 => some (pos+10,1)
    | 309 => some (stack+155,1)
    | 310 => some (pos+11,1)
    | 318 => some (stream+24,8)
    | 320 => some (receipt,8)
    | 322 => some (stack,8)
    | 323 => some (stack+8,8)
    | 324 => some (stack+16,8)
    | 325 => some (stack+24,8)
    | 326 => some (stack+32,8)
    | 327 => some (stack+40,8)
    | 328 => some (stack+48,8)
    | 329 => some (stack+56,8)
    | 330 => some (stack+64,8)
    | 331 => some (stack+72,8)
    | 332 => some (stack+80,8)
    | 333 => some (stack+88,8)
    | 334 => some (stack+96,8)
    | _ => none
  event b site access

def traceAt (b base stack arg dst receipt : Word) (q : Request) (e : Edge) : List Observation :=
  (code q e).map (observation b base stack arg dst receipt q e.cursor)

end Libp2p.YamuxEmit.RISCV64
