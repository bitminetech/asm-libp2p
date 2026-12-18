import Models.YamuxEmitARM64Segments
import Requirements.YamuxEmit
namespace Libp2p.YamuxEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)

def yamux_headerBase (b : Word) := b-288
def chunk_takeBase (b : Word) := b-176

def resume (b : Word) : Op → Word
  | .resetCall => b+148
  | .openCall => b+276
  | .updateCall => b+408
  | .takeCall _ _ => b+544
  | .writeCall _ _ => b+608
  | .closeCall => b+736
  | _ => b

def code (_q : Request) : Edge → List (Fin 208)
  | ⟨.start, _⟩ => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]
  | ⟨.normal, _⟩ => [18, 19]
  | ⟨.resetFull, _⟩ => [18, 19, 20, 21, 22]
  | ⟨.resetCall, _⟩ => [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]
  | ⟨.resetDone, _⟩ => [37, 38, 39, 40, 41, 42, 43, 44, 45]
  | ⟨.ready, _⟩ => [46, 47]
  | ⟨.openFull, _⟩ => [46, 47, 48, 49, 50]
  | ⟨.openCall, _⟩ => [46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68]
  | ⟨.ack, _⟩ => [69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81]
  | ⟨.synOnly, _⟩ => [69, 70, 71, 72, 73, 74, 75, 76, 77, 81]
  | ⟨.small, _⟩ => [82, 83, 84]
  | ⟨.updateFull, _⟩ => [82, 83, 84, 85, 86, 87]
  | ⟨.updateCall, _⟩ => [82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101]
  | ⟨.updateDone, _⟩ => [102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113]
  | ⟨.empty, _⟩ => [114, 115, 116]
  | ⟨.stalled _ _, _⟩ => [114, 115, 116, 117, 118]
  | ⟨.dataFull _ _, _⟩ => [114, 115, 116, 117, 118, 119, 120, 121]
  | ⟨.takeCall _ _, _⟩ => [114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135]
  | ⟨.writeCall _ _, _⟩ => [136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151]
  | ⟨.advance _ _, _⟩ => [152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162]
  | ⟨.noFin, _⟩ => [163, 164]
  | ⟨.finSent, _⟩ => [163, 164, 165, 166]
  | ⟨.closeFull, _⟩ => [163, 164, 165, 166, 167, 168, 169]
  | ⟨.closeCall, _⟩ => [163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183]
  | ⟨.closeDone, _⟩ => [184, 185, 186, 187, 188, 189, 190, 191]
  | ⟨.both, _⟩ => [192, 193, 194, 195, 196]
  | ⟨.one, _⟩ => [192, 193, 194, 195]
  | ⟨.leave, _⟩ => [197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207]

def event (b base stack arg dst receipt : Word) (q : Request) (s : Cursor) (site : Fin 208) : Observation :=
  let stream := base+word q.slot
  let conn := base+word q.conn
  let pos := dst+s.pos q
  let access : List Access := match site.val with
    | 0 => [.write (stack) 8,.write (stack+8) 8]
    | 2 => [.write (stack+16) 8,.write (stack+16+8) 8]
    | 3 => [.write (stack+32) 8,.write (stack+32+8) 8]
    | 4 => [.write (stack+48) 8,.write (stack+48+8) 8]
    | 5 => [.write (stack+64) 8,.write (stack+64+8) 8]
    | 6 => [.write (stack+80) 8,.write (stack+80+8) 8]
    | 9 => [.read (arg) 8,.read (arg+8) 8]
    | 10 => [.read (arg+16) 8,.read (arg+16+8) 8]
    | 16 => [.read (stream+24) 8]
    | 17 => [.read (stream+16) 8]
    | 28 => [.write (stack+96) 8,.write (stack+96+8) 8]
    | 29 => [.write (stack+112) 8,.write (stack+112+8) 8]
    | 30 => [.write (stack+144) 8]
    | 37 => [.read (stack+144) 8]
    | 38 => [.read (stack+128) 8]
    | 39 => [.write (pos) 8]
    | 40 => [.read (stack+136) 4]
    | 41 => [.write (pos+8) 4]
    | 60 => [.write (stack+96) 8,.write (stack+96+8) 8]
    | 61 => [.write (stack+112) 8,.write (stack+112+8) 8]
    | 62 => [.write (stack+144) 8]
    | 69 => [.read (stack+144) 8]
    | 70 => [.read (stack+128) 8]
    | 71 => [.write (pos) 8]
    | 72 => [.read (stack+136) 4]
    | 73 => [.write (pos+8) 4]
    | 78 => [.read (conn+1536) 8]
    | 80 => [.write (conn+1536) 8]
    | 82 => [.read (stream+80) 8]
    | 93 => [.write (stack+96) 8,.write (stack+96+8) 8]
    | 94 => [.write (stack+112) 8,.write (stack+112+8) 8]
    | 95 => [.write (stack+144) 8]
    | 102 => [.read (stack+144) 8]
    | 103 => [.read (stack+128) 8]
    | 104 => [.write (pos) 8]
    | 105 => [.read (stack+136) 4]
    | 106 => [.write (pos+8) 4]
    | 109 => [.read (stream+80) 8]
    | 110 => [.read (stream+72) 8]
    | 112 => [.write (stream+72) 8]
    | 113 => [.write (stream+80) 8]
    | 114 => [.read (stream+88) 8]
    | 117 => [.read (stream+64) 8]
    | 127 => [.read (stream+88) 8]
    | 130 => [.write (stack+96) 8,.write (stack+96+8) 8]
    | 131 => [.write (stack+112) 8,.write (stack+112+8) 8]
    | 136 => [.read (stack+104) 8]
    | 143 => [.write (stack+96) 8,.write (stack+96+8) 8]
    | 144 => [.write (stack+112) 8,.write (stack+112+8) 8]
    | 145 => [.write (stack+144) 8]
    | 152 => [.read (stack+144) 8]
    | 153 => [.read (stack+128) 8]
    | 154 => [.write (pos) 8]
    | 155 => [.read (stack+136) 4]
    | 156 => [.write (pos+8) 4]
    | 159 => [.read (stream+64) 8]
    | 161 => [.write (stream+64) 8]
    | 175 => [.write (stack+96) 8,.write (stack+96+8) 8]
    | 176 => [.write (stack+112) 8,.write (stack+112+8) 8]
    | 177 => [.write (stack+144) 8]
    | 184 => [.read (stack+144) 8]
    | 185 => [.read (stack+128) 8]
    | 186 => [.write (pos) 8]
    | 187 => [.read (stack+136) 4]
    | 188 => [.write (pos+8) 4]
    | 197 => [.write (stream+24) 8]
    | 199 => [.write (receipt) 8]
    | 201 => [.read (stack+80) 8,.read (stack+80+8) 8]
    | 202 => [.read (stack+64) 8,.read (stack+64+8) 8]
    | 203 => [.read (stack+48) 8,.read (stack+48+8) 8]
    | 204 => [.read (stack+32) 8,.read (stack+32+8) 8]
    | 205 => [.read (stack+16) 8,.read (stack+16+8) 8]
    | 206 => [.read (stack) 8,.read (stack+8) 8]
    | _ => []
  (b+word (4 * site.val),access)

def traceAt (b base stack arg dst receipt : Word) (q : Request) (e : Edge) : List Observation :=
  (code q e).map (event b base stack arg dst receipt q e.cursor)

end Libp2p.YamuxEmit.ARM64
