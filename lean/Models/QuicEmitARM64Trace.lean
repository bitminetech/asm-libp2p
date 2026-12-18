import Models.QuicEmitARM64Segments
import Requirements.QuicEmit
namespace Libp2p.QuicEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)

def qresetBase (b : Word) := b-28816
def qeventBase (b : Word) := b-28992
def stream_handleBase (b : Word) := b-73712
def qroomBase (b : Word) := b-29040
def chunk_takeBase (b : Word) := b-64432

def resume (b : Word) : Op → Word
  | .resetCall => b+84
  | .openCall => b+136
  | .handleCall => b+200
  | .roomCall _ _ => b+300
  | .writeCall _ _ => b+360
  | .takeCall _ _ => b+452
  | .closeCall => b+520
  | _ => b

def code (_q : Request) : Edge → List (Fin 158)
  | ⟨.start, _⟩ => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
  | ⟨.resetting, _⟩ => [13, 14]
  | ⟨.normal, _⟩ => [13, 14]
  | ⟨.unbound, _⟩ => [15]
  | ⟨.resetCall, _⟩ => [15, 16, 17, 18, 19, 20]
  | ⟨.resetFull, _⟩ => [21]
  | ⟨.resetDone, _⟩ => [21]
  | ⟨.kill, _⟩ => [22, 23]
  | ⟨.openedAlready, _⟩ => [24, 25]
  | ⟨.openCall, _⟩ => [24, 25, 26, 27, 28, 29, 30, 31, 32, 33]
  | ⟨.openFull, _⟩ => [34, 40, 41]
  | ⟨.handleCall, _⟩ => [34, 35, 36, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 48, 49]
  | ⟨.tag, _⟩ => [50, 51, 52]
  | ⟨.waitWire, _⟩ => [53]
  | ⟨.ready, _⟩ => [53]
  | ⟨.empty, _⟩ => [54, 55, 56]
  | ⟨.stalled _ _, _⟩ => [54, 55, 56, 57, 58, 59, 60]
  | ⟨.roomCall _ _, _⟩ => [54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74]
  | ⟨.roomFull _ _, _⟩ => [75, 76, 77]
  | ⟨.writeCall _ _, _⟩ => [75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89]
  | ⟨.takeCall _ _, _⟩ => [90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112]
  | ⟨.advance _ _, _⟩ => [113, 114, 115, 116, 117]
  | ⟨.noFin, _⟩ => [118, 119]
  | ⟨.finSent, _⟩ => [118, 119, 120, 121]
  | ⟨.closeCall, _⟩ => [118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129]
  | ⟨.closeFull, _⟩ => [130, 136, 137]
  | ⟨.closeDone, _⟩ => [130, 131, 132, 133, 134, 135, 137, 138, 139]
  | ⟨.both, _⟩ => [140, 141, 142, 143, 144]
  | ⟨.one, _⟩ => [140, 141, 142, 143]
  | ⟨.success, _⟩ => [145, 146]
  | ⟨.blocked, _⟩ => [147]
  | ⟨.returnOk, _⟩ => [148, 149, 150, 151, 152, 153, 154, 155, 156, 157]
  | ⟨.returnFull, _⟩ => [148, 149, 150, 151, 152, 153, 154, 155, 156, 157]

def event (b base stack arg dst : Word) (q : Request) (s : Cursor) (site : Fin 158) : Observation :=
  let stream := base+word q.slot
  let pos := base+word q.events+word s.pos
  let access : List Access := match site.val with
    | 0 => [.write (stack) 8,.write (stack+8) 8]
    | 2 => [.write (stack+16) 8,.write (stack+16+8) 8]
    | 3 => [.write (stack+32) 8,.write (stack+32+8) 8]
    | 4 => [.write (stack+48) 8,.write (stack+48+8) 8]
    | 5 => [.write (stack+64) 8,.write (stack+64+8) 8]
    | 6 => [.write (stack+80) 8,.write (stack+80+8) 8]
    | 9 => [.read (arg) 8,.read (arg+8) 8]
    | 11 => [.read (stream+24) 8]
    | 12 => [.read (stream+16) 8]
    | 16 => [.write (stack+96) 8]
    | 17 => [.read (base+1504) 8]
    | 28 => [.write (stack+96) 8,.write (stack+96+8) 8]
    | 29 => [.read (base+1504) 8]
    | 35 => [.read (base+1504) 8]
    | 37 => [.read (stack+112) 8]
    | 43 => [.write (pos+16) 8]
    | 45 => [.write (stack+96) 8]
    | 50 => [.read (stack+104) 8]
    | 51 => [.write (pos+24) 8]
    | 54 => [.read (stream+88) 8]
    | 57 => [.read (base+1288) 8]
    | 58 => [.read (stream+360) 8]
    | 63 => [.read (base+s.head-16+24) 8]
    | 64 => [.read (base+s.head-16+32) 8]
    | 71 => [.read (base+1504) 8]
    | 75 => [.read (stack+96) 8]
    | 84 => [.write (stack+96) 8,.write (stack+96+8) 8]
    | 85 => [.read (base+1504) 8]
    | 91 => [.read (base+1504) 8]
    | 93 => [.read (stack+112) 8]
    | 99 => [.write (pos+16) 8]
    | 100 => [.write (pos+24) 8]
    | 104 => [.read (stream+88) 8]
    | 107 => [.write (stack+96) 8,.write (stack+96+8) 8]
    | 108 => [.write (stack+112) 8,.write (stack+112+8) 8]
    | 113 => [.read (stack+104) 8]
    | 114 => [.read (stream+360) 8]
    | 116 => [.write (stream+360) 8]
    | 124 => [.write (stack+96) 8,.write (stack+96+8) 8]
    | 125 => [.read (base+1504) 8]
    | 131 => [.read (base+1504) 8]
    | 133 => [.read (stack+112) 8]
    | 138 => [.write (pos+16) 8]
    | 148 => [.write (stream+24) 8]
    | 149 => [.write (dst) 8]
    | 151 => [.read (stack+80) 8,.read (stack+80+8) 8]
    | 152 => [.read (stack+64) 8,.read (stack+64+8) 8]
    | 153 => [.read (stack+48) 8,.read (stack+48+8) 8]
    | 154 => [.read (stack+32) 8,.read (stack+32+8) 8]
    | 155 => [.read (stack+16) 8,.read (stack+16+8) 8]
    | 156 => [.read (stack) 8,.read (stack+8) 8]
    | _ => []
  (b+word (4 * site.val),access)

def traceAt (b base stack arg dst : Word) (q : Request) (e : Edge) : List Observation :=
  (code q e).map (event b base stack arg dst q e.cursor)

end Libp2p.QuicEmit.ARM64
