import Models.MplexEmitRISCV64
import Requirements.MplexEmitReceipts
noncomputable section
namespace Libp2p.MplexEmit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def event (base : Address) (i : Fin 168) (data : Option (Address × Nat) := none) : Observation :=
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

def mplex_headerBase (b : Word) := b-1568
def chunk_takeBase (b : Word) := b-1536

def resume (b : Word) : Op → Word
  | .resetCall => b+384
  | .openCall => b+384
  | .writeCall _ _ => b+384
  | .takeCall _ _ => b+576
  | .closeCall => b+384
  | _ => b


def observation (b base stack arg _dst receipt source out : Word) (q : Request) (s : Cursor) (site : Fin 168) : Observation :=
  let stream := base+word q.slot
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
    | 16 => some (arg+8,8)
    | 17 => some (arg+16,8)
    | 18 => some (arg+24,8)
    | 23 => some (stream+24,8)
    | 24 => some (stream+16,8)
    | 48 => some (out,1)
    | 53 => some (stream+88,8)
    | 61 => some (base+s.head+8,8)
    | 62 => some (base+s.head+16,8)
    | 90 => some (stack+144,8)
    | 91 => some (stack+152,8)
    | 92 => some (stack+208,8)
    | 96 => some (stack+208,8)
    | 97 => some (stack+160,8)
    | 99 => some (source,1)
    | 100 => some (out,1)
    | 105 => some (stack+184,8)
    | 107 => some (source,1)
    | 108 => some (out,1)
    | 124 => some (source,1)
    | 125 => some (out,1)
    | 133 => some (stream+88,8)
    | 136 => some (stack+144,8)
    | 137 => some (stack+152,8)
    | 138 => some (stack+160,8)
    | 139 => some (stack+168,8)
    | 144 => some (stack+152,8)
    | 149 => some (stream+24,8)
    | 151 => some (receipt,8)
    | 153 => some (stack,8)
    | 154 => some (stack+8,8)
    | 155 => some (stack+16,8)
    | 156 => some (stack+24,8)
    | 157 => some (stack+32,8)
    | 158 => some (stack+40,8)
    | 159 => some (stack+48,8)
    | 160 => some (stack+56,8)
    | 161 => some (stack+64,8)
    | 162 => some (stack+72,8)
    | 163 => some (stack+80,8)
    | 164 => some (stack+88,8)
    | 165 => some (stack+96,8)
    | _ => none
  event b site access

def block (b base stack arg dst receipt : Word) (q : Request) (s : Cursor)
    (source out : Word) (path : List (Fin 168)) :=
  path.map (observation b base stack arg dst receipt source out q s)

def walk (run : Word → Word → List Observation) (src dst : Word) (backward : Bool) :
    Nat → List Observation
  | 0 => []
  | n+1 => run src dst ++ walk run (if backward then src-1 else src+1) (dst+1) backward n

abbrev Block := Word → Word → List (Fin 168) → List Observation

def decimalTrace (run : Block) (stack : Word) (count : Nat) :=
  walk (fun src out => run src out [44, 45, 46, 47, 48, 49, 50, 51]) 0 (stack+112) false count

def wireTrace (run : Block) (stack dst : Word) (q : Request) (header : Header) :=
  let first := bytes (key q header)
  let second := bytes header.length
  run 0 0 [96, 97, 98] ++
  walk (fun src out => run src out [99, 100, 101, 102, 103, 104]) (stack+168) dst false first.length ++
  run 0 0 [105, 106] ++
  walk (fun src out => run src out [107, 108, 109, 110, 111, 112]) (stack+192) (dst+word first.length) false second.length

def nameTrace (run : Block) (stack dst : Word) (q : Request) :=
  walk (fun src out => run src out [122, 123, 124, 125, 126, 127]) (stack+112+word (name q).length-1)
    (dst+Header.size q (openHeader q)) true (name q).length

def traceAt (b base stack arg dst receipt : Word) (q : Request) (e : Edge) : List Observation :=
  let s := e.cursor
  let run := block b base stack arg dst receipt q s
  let pos := dst + s.pos q
  match e.op with
  | .start => run 0 0 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]
  | .normal => run 0 0 [25, 26]
  | .resetFull => run 0 0 [25, 26, 27, 28, 29]
  | .resetCall => run 0 0 [25, 26, 27, 28, 29, 30, 31, 32, 33, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95]
  | .resetDone => wireTrace run stack pos q (resetHeader s) ++
    run 0 0 [113, 114, 115, 116, 117, 118, 119, 120]
  | .ready => run 0 0 [34, 35]
  | .openFull => run 0 0 [34, 35, 36, 37, 38]
  | .openCall => run 0 0 [34, 35, 36, 37, 38, 39, 40, 41, 42, 43] ++ decimalTrace run stack (name q).length ++
    run 0 0 [52, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95]
  | .openDone => wireTrace run stack pos q (openHeader q) ++
    run 0 0 [113, 114, 121] ++ nameTrace run stack pos q ++ run 0 0 [128, 129]
  | .empty => run 0 0 [53, 54, 55]
  | .dataFull _ _ => run 0 0 [53, 54, 55, 56, 57, 58]
  | .writeCall h _ => run 0 0 [53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64] ++
    (if h.length-h.sent < s.room q-16 then [] else run 0 0 [65]) ++ run 0 0 [66, 67, 68, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95]
  | .publish h _ => wireTrace run stack pos q (dataHeader q s h) ++
    run 0 0 [113, 114, 115, 116]
  | .takeCall _ _ => run 0 0 [130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143]
  | .advance _ _ => run 0 0 [144, 145, 146]
  | .noFin => run 0 0 [69, 70]
  | .finSent => run 0 0 [69, 70, 71, 72]
  | .closeFull => run 0 0 [69, 70, 71, 72, 73, 74, 75]
  | .closeCall => run 0 0 [69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95]
  | .closeDone => wireTrace run stack pos q (closeHeader s) ++
    run 0 0 [113, 114, 115, 116, 117, 118, 147, 148]
  | .both => run 0 0 [80, 81, 82, 83, 84, 85]
  | .one => run 0 0 [80, 81]
  | .remote => run 0 0 [80, 81, 82, 83]
  | .leave => run 0 0 [149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167]

end Libp2p.MplexEmit.RISCV64
