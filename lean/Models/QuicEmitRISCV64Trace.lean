import Models.QuicEmitRISCV64Placement
import Requirements.QuicEmit
noncomputable section
namespace Libp2p.QuicEmit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def event (base : Address) (i : Fin 178) (data : Option (Address × Nat) := none) : Observation :=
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

def qresetBase (b : Word) := b-22528
def qeventBase (b : Word) := b-22656
def stream_handleBase (b : Word) := b-58400
def qroomBase (b : Word) := b-22704
def chunk_takeBase (b : Word) := b-50944

def resume (b : Word) : Op → Word
  | .resetCall => b+116
  | .openCall => b+172
  | .handleCall => b+236
  | .roomCall _ _ => b+336
  | .writeCall _ _ => b+400
  | .takeCall _ _ => b+500
  | .closeCall => b+572
  | _ => b

def code (q : Request) : Edge → List (Fin 178)
  | ⟨.start, _⟩ => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]
  | ⟨.resetting, _⟩ => [21, 22]
  | ⟨.normal, _⟩ => [21, 22]
  | ⟨.unbound, _⟩ => [23]
  | ⟨.resetCall, _⟩ => [23, 24, 25, 26, 27, 28]
  | ⟨.resetFull, _⟩ => [29]
  | ⟨.resetDone, _⟩ => [29]
  | ⟨.kill, _⟩ => [30, 31]
  | ⟨.openedAlready, _⟩ => [32, 33]
  | ⟨.openCall, _⟩ => [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42]
  | ⟨.openFull, _⟩ => [43, 49, 50]
  | ⟨.handleCall, _⟩ => [43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56, 57, 58]
  | ⟨.tag, _⟩ => [59, 60, 61]
  | ⟨.waitWire, _⟩ => [62]
  | ⟨.ready, _⟩ => [62]
  | ⟨.empty, _⟩ => [63, 64, 65]
  | ⟨.stalled _ _, _⟩ => [63, 64, 65, 66, 67, 68]
  | ⟨.roomCall h _, s⟩ => [63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75] ++ (if q.window - s.flight ≤ h.length - h.sent then [] else [76]) ++
    [77, 78] ++ (if least (q.window - s.flight) (h.length - h.sent) ≤ 16384 then [] else [79]) ++
    [80, 81, 82, 83]
  | ⟨.roomFull _ _, _⟩ => [84, 85, 86]
  | ⟨.writeCall h _, s⟩ => [84, 85, 86, 87, 88] ++ (if available q s h ≤ s.room - 40 then [] else [89]) ++
    [90, 91, 92, 93, 94, 95, 96, 97, 98, 99]
  | ⟨.takeCall _ _, _⟩ => [100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124]
  | ⟨.advance _ _, _⟩ => [125, 126, 127, 128, 129]
  | ⟨.noFin, _⟩ => [130, 131]
  | ⟨.finSent, _⟩ => [130, 131, 132, 133]
  | ⟨.closeCall, _⟩ => [130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142]
  | ⟨.closeFull, _⟩ => [143, 149, 150]
  | ⟨.closeDone, _⟩ => [143, 144, 145, 146, 147, 148, 150, 151, 152]
  | ⟨.both, _⟩ => [153, 154, 155, 156]
  | ⟨.one, _⟩ => [153, 154, 155]
  | ⟨.success, _⟩ => [157, 158]
  | ⟨.blocked, _⟩ => [159]
  | ⟨.returnOk, _⟩ => [160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177]
  | ⟨.returnFull, _⟩ => [160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177]

def observation (b base stack arg dst : Word) (q : Request) (s : Cursor) (site : Fin 178) : Observation :=
  let stream := base+word q.slot
  let pos := base+word q.events+word s.pos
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
    | 19 => some (stream+24,8)
    | 20 => some (stream+16,8)
    | 24 => some (stack+112,8)
    | 25 => some (base+1504,8)
    | 36 => some (stack+112,8)
    | 37 => some (stack+120,8)
    | 38 => some (base+1504,8)
    | 44 => some (base+1504,8)
    | 46 => some (stack+128,8)
    | 52 => some (pos+16,8)
    | 54 => some (stack+112,8)
    | 59 => some (stack+120,8)
    | 60 => some (pos+24,8)
    | 63 => some (stream+88,8)
    | 66 => some (base+1288,8)
    | 67 => some (stream+360,8)
    | 72 => some (base+s.head-16+24,8)
    | 73 => some (base+s.head-16+32,8)
    | 80 => some (base+1504,8)
    | 84 => some (stack+112,8)
    | 93 => some (stack+112,8)
    | 94 => some (stack+120,8)
    | 95 => some (base+1504,8)
    | 101 => some (base+1504,8)
    | 103 => some (stack+128,8)
    | 109 => some (pos+16,8)
    | 110 => some (pos+24,8)
    | 114 => some (stream+88,8)
    | 117 => some (stack+112,8)
    | 118 => some (stack+120,8)
    | 119 => some (stack+128,8)
    | 120 => some (stack+136,8)
    | 125 => some (stack+120,8)
    | 126 => some (stream+360,8)
    | 128 => some (stream+360,8)
    | 136 => some (stack+112,8)
    | 137 => some (stack+120,8)
    | 138 => some (base+1504,8)
    | 144 => some (base+1504,8)
    | 146 => some (stack+128,8)
    | 151 => some (pos+16,8)
    | 160 => some (stream+24,8)
    | 161 => some (dst,8)
    | 163 => some (stack,8)
    | 164 => some (stack+8,8)
    | 165 => some (stack+16,8)
    | 166 => some (stack+24,8)
    | 167 => some (stack+32,8)
    | 168 => some (stack+40,8)
    | 169 => some (stack+48,8)
    | 170 => some (stack+56,8)
    | 171 => some (stack+64,8)
    | 172 => some (stack+72,8)
    | 173 => some (stack+80,8)
    | 174 => some (stack+88,8)
    | 175 => some (stack+96,8)
    | _ => none
  event b site access

def traceAt (b base stack arg dst : Word) (q : Request) (e : Edge) : List Observation :=
  (code q e).map (observation b base stack arg dst q e.cursor)

end Libp2p.QuicEmit.RISCV64
