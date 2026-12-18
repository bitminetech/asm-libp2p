import Models.QuicEmitX86_64Segments
import Requirements.QuicEmit
namespace Libp2p.QuicEmit.X86_64
open X86
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)

def qresetBase (b : Word) := b-32032
def qeventBase (b : Word) := b-32192
def stream_handleBase (b : Word) := b-79632
def qroomBase (b : Word) := b-32224
def chunk_takeBase (b : Word) := b-70176

def resume (b : Word) : Op → Word
  | .resetCall => b+85
  | .openCall => b+166
  | .handleCall => b+236
  | .roomCall _ _ => b+351
  | .writeCall _ _ => b+435
  | .takeCall _ _ => b+555
  | .closeCall => b+642
  | _ => b

def code (_q : Request) : Edge → List (Fin 176)
  | ⟨.start, _⟩ => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
  | ⟨.resetting, _⟩ => [16, 17]
  | ⟨.normal, _⟩ => [16, 17]
  | ⟨.unbound, _⟩ => [18, 19]
  | ⟨.resetCall, _⟩ => [18, 19, 20, 21, 22, 23]
  | ⟨.resetFull, _⟩ => [24, 25]
  | ⟨.resetDone, _⟩ => [24, 25]
  | ⟨.kill, _⟩ => [26, 27]
  | ⟨.openedAlready, _⟩ => [28, 29]
  | ⟨.openCall, _⟩ => [28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38]
  | ⟨.openFull, _⟩ => [39, 40, 45, 46, 47]
  | ⟨.handleCall, _⟩ => [39, 40, 41, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56]
  | ⟨.tag, _⟩ => [57, 58, 59]
  | ⟨.waitWire, _⟩ => [60, 61]
  | ⟨.ready, _⟩ => [60, 61]
  | ⟨.empty, _⟩ => [62, 63, 64]
  | ⟨.stalled _ _, _⟩ => [62, 63, 64, 65, 66, 67]
  | ⟨.roomCall _ _, _⟩ => [62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79]
  | ⟨.roomFull _ _, _⟩ => [80, 81, 82]
  | ⟨.writeCall _ _, _⟩ => [80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97]
  | ⟨.takeCall _ _, _⟩ => [98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126]
  | ⟨.advance _ _, _⟩ => [127, 128, 129, 130]
  | ⟨.noFin, _⟩ => [131, 132]
  | ⟨.finSent, _⟩ => [131, 132, 133, 134]
  | ⟨.closeCall, _⟩ => [131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143]
  | ⟨.closeFull, _⟩ => [144, 145, 150, 151, 152]
  | ⟨.closeDone, _⟩ => [144, 145, 146, 147, 148, 149, 151, 152, 153, 154, 155]
  | ⟨.both, _⟩ => [156, 157, 158, 159, 160]
  | ⟨.one, _⟩ => [156, 157, 158, 159]
  | ⟨.success, _⟩ => [161, 162]
  | ⟨.blocked, _⟩ => [163]
  | ⟨.returnOk, _⟩ => [164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175]
  | ⟨.returnFull, _⟩ => [164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175]

def event (b base stack arg dst : Word) (q : Request) (s : Cursor) (site : Fin 176) : Observation :=
  let stream := base+word q.slot
  let pos := base+word q.events+word s.pos
  let read := match site.val with
    | 9 => some (arg,8)
    | 10 => some (arg+8,8)
    | 12 => some (stream+24,8)
    | 14 => some (stream+16,8)
    | 16 => some (stack,8)
    | 18 => some (stack+8,8)
    | 20 => some (base+1504,8)
    | 26 => some (stack,8)
    | 28 => some (stack,8)
    | 34 => some (base+1504,8)
    | 41 => some (base+1504,8)
    | 43 => some (stack+48,8)
    | 57 => some (stack+48,8)
    | 59 => some (stack,8)
    | 60 => some (stack+8,8)
    | 62 => some (stream+88,8)
    | 65 => some (base+1288,8)
    | 66 => some (stream+360,8)
    | 68 => some (base+s.head+8,8)
    | 69 => some (base+s.head+16,8)
    | 76 => some (base+1504,8)
    | 80 => some (stack+32,8)
    | 84 => some (stack+16,8)
    | 93 => some (base+1504,8)
    | 100 => some (base+1504,8)
    | 102 => some (stack+48,8)
    | 108 => some (stack+8,8)
    | 110 => some (stack+16,8)
    | 114 => some (stack+16,8)
    | 115 => some (stream+88,8)
    | 127 => some (stack+40,8)
    | 128 => some (stack+16,8)
    | 129 => some (stream+360,8)
    | 131 => some (stack,8)
    | 133 => some (stack,8)
    | 139 => some (base+1504,8)
    | 146 => some (base+1504,8)
    | 148 => some (stack+48,8)
    | 153 => some (stack+8,8)
    | 155 => some (stack,8)
    | 156 => some (stack,8)
    | 160 => some (stack,8)
    | 165 => some (stack,8)
    | 169 => some (stack+72,8)
    | 170 => some (stack+80,8)
    | 171 => some (stack+88,8)
    | 172 => some (stack+96,8)
    | 173 => some (stack+104,8)
    | 174 => some (stack+112,8)
    | 175 => some (stack+120,8)
    | _ => none
  let write := match site.val with
    | 0 => some (stack+112,8)
    | 1 => some (stack+104,8)
    | 2 => some (stack+96,8)
    | 3 => some (stack+88,8)
    | 4 => some (stack+80,8)
    | 5 => some (stack+72,8)
    | 13 => some (stack,8)
    | 15 => some (stack+8,8)
    | 23 => some (stack-8,8)
    | 26 => some (stack,8)
    | 32 => some (stack+32,8)
    | 33 => some (stack+40,8)
    | 38 => some (stack-8,8)
    | 49 => some (pos+16,8)
    | 52 => some (stack+40,8)
    | 56 => some (stack-8,8)
    | 58 => some (pos+24,8)
    | 59 => some (stack,8)
    | 75 => some (stack+16,8)
    | 79 => some (stack-8,8)
    | 87 => some (stack+16,8)
    | 91 => some (stack+32,8)
    | 92 => some (stack+40,8)
    | 97 => some (stack-8,8)
    | 109 => some (pos+16,8)
    | 111 => some (pos+24,8)
    | 117 => some (stack+32,8)
    | 118 => some (stack+40,8)
    | 119 => some (stack+48,8)
    | 122 => some (stack+56,8)
    | 126 => some (stack-8,8)
    | 129 => some (stream+360,8)
    | 137 => some (stack+32,8)
    | 138 => some (stack+40,8)
    | 143 => some (stack-8,8)
    | 154 => some (pos+16,8)
    | 155 => some (stack,8)
    | 160 => some (stack,8)
    | 164 => some (dst,8)
    | 166 => some (stream+24,8)
    | _ => none
  ⟨b+word offsets[site.val]!,instructions[site.val]!.len,read,write⟩

def traceAt (b base stack arg dst : Word) (q : Request) (e : Edge) : List Observation :=
  (code q e).map (event b base stack arg dst q e.cursor)

end Libp2p.QuicEmit.X86_64
