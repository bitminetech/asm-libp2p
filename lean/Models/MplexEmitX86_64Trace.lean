import Models.MplexEmitX86_64Segments
import Requirements.MplexEmitReceipts
namespace Libp2p.MplexEmit.X86_64
open X86
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)

def mplex_headerBase (b : Word) := b-1200
def chunk_takeBase (b : Word) := b-1152

def resume (b : Word) : Op → Word
  | .resetCall => b+409
  | .openCall => b+409
  | .writeCall _ _ => b+409
  | .takeCall _ _ => b+594
  | .closeCall => b+409
  | _ => b


def event (b base stack arg _dst receipt source out : Word) (q : Request) (s : Cursor) (site : Fin 166) : Observation :=
  let stream := base+word q.slot
  let read := match site.val with
    | 9 => some (arg+8,8)
    | 11 => some (arg+16,8)
    | 14 => some (arg+24,8)
    | 16 => some (stream+24,8)
    | 18 => some (stream+16,8)
    | 38 => some (stack+8,8)
    | 50 => some (stream+88,8)
    | 59 => some (base+s.head+8,8)
    | 60 => some (base+s.head+16,8)
    | 64 => some (stack,8)
    | 69 => some (stack,8)
    | 83 => some (stack,8)
    | 88 => some (stack,8)
    | 90 => some (stack+8,8)
    | 92 => some (stack+16,8)
    | 93 => some (stack+24,8)
    | 99 => some (stack+80,8)
    | 101 => some (source,1)
    | 107 => some (stack+104,8)
    | 109 => some (source,1)
    | 115 => some (stack+16,8)
    | 122 => some (stack,8)
    | 124 => some (stack+24,8)
    | 126 => some (source,1)
    | 131 => some (stack,8)
    | 135 => some (stack+24,8)
    | 136 => some (stream+88,8)
    | 148 => some (stack+72,8)
    | 151 => some (stack,8)
    | 153 => some (stack,8)
    | 159 => some (stack+152,8)
    | 160 => some (stack+160,8)
    | 161 => some (stack+168,8)
    | 162 => some (stack+176,8)
    | 163 => some (stack+184,8)
    | 164 => some (stack+192,8)
    | 165 => some (stack+200,8)
    | _ => none
  let write := match site.val with
    | 0 => some (stack+192,8)
    | 1 => some (stack+184,8)
    | 2 => some (stack+176,8)
    | 3 => some (stack+168,8)
    | 4 => some (stack+160,8)
    | 5 => some (stack+152,8)
    | 17 => some (stack,8)
    | 19 => some (stack+8,8)
    | 28 => some (stack+16,8)
    | 29 => some (stack+24,8)
    | 37 => some (stack+16,8)
    | 44 => some (out,1)
    | 48 => some (stack+24,8)
    | 63 => some (stack+24,8)
    | 67 => some (stack+16,8)
    | 80 => some (stack+16,8)
    | 81 => some (stack+24,8)
    | 88 => some (stack,8)
    | 94 => some (stack+64,8)
    | 95 => some (stack+72,8)
    | 98 => some (stack-8,8)
    | 102 => some (out,1)
    | 110 => some (out,1)
    | 122 => some (stack,8)
    | 127 => some (out,1)
    | 131 => some (stack,8)
    | 138 => some (stack+64,8)
    | 139 => some (stack+72,8)
    | 140 => some (stack+80,8)
    | 143 => some (stack+88,8)
    | 147 => some (stack-8,8)
    | 151 => some (stack,8)
    | 154 => some (stream+24,8)
    | 156 => some (receipt,8)
    | _ => none
  ⟨b+word offsets[site.val]!,instructions[site.val]!.len,read,write⟩

def block (b base stack arg dst receipt : Word) (q : Request) (s : Cursor)
    (source out : Word) (path : List (Fin 166)) :=
  path.map (event b base stack arg dst receipt source out q s)

def walk (run : Word → Word → List Observation) (src dst : Word) (backward : Bool) :
    Nat → List Observation
  | 0 => []
  | n+1 => run src dst ++ walk run (if backward then src-1 else src+1) (dst+1) backward n

abbrev Block := Word → Word → List (Fin 166) → List Observation

def decimalTrace (run : Block) (stack : Word) (count : Nat) :=
  walk (fun src out => run src out [41, 42, 43, 44, 45, 46, 47]) 0 (stack+32) false count

def wireTrace (run : Block) (stack dst : Word) (q : Request) (header : Header) :=
  let first := bytes (key q header)
  let second := bytes header.length
  run 0 0 [99, 100] ++
  walk (fun src out => run src out [101, 102, 103, 104, 105, 106]) (stack+88) dst false first.length ++
  run 0 0 [107, 108] ++
  walk (fun src out => run src out [109, 110, 111, 112, 113, 114]) (stack+112) (dst+word first.length) false second.length

def nameTrace (run : Block) (stack dst : Word) (q : Request) :=
  walk (fun src out => run src out [125, 126, 127, 128, 129, 130]) (stack+32+word (name q).length-1)
    (dst+Header.size q (openHeader q)) true (name q).length

def traceAt (b base stack arg dst receipt : Word) (q : Request) (e : Edge) : List Observation :=
  let s := e.cursor
  let run := block b base stack arg dst receipt q s
  let pos := dst + s.pos q
  match e.op with
  | .start => run 0 0 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
  | .normal => run 0 0 [20, 21]
  | .resetFull => run 0 0 [20, 21, 22, 23, 24, 25]
  | .resetCall => run 0 0 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 90, 91, 92, 93, 94, 95, 96, 97, 98]
  | .resetDone => wireTrace run stack pos q (resetHeader s) ++
    run 0 0 [115, 116, 117, 118, 119, 120, 121, 122, 123]
  | .ready => run 0 0 [31, 32]
  | .openFull => run 0 0 [31, 32, 33, 34, 35, 36]
  | .openCall => run 0 0 [31, 32, 33, 34, 35, 36, 37, 38, 39, 40] ++ decimalTrace run stack (name q).length ++
    run 0 0 [48, 49, 90, 91, 92, 93, 94, 95, 96, 97, 98]
  | .openDone => wireTrace run stack pos q (openHeader q) ++
    run 0 0 [115, 116, 117, 124] ++ nameTrace run stack pos q ++ run 0 0 [131, 132]
  | .empty => run 0 0 [50, 51, 52]
  | .dataFull _ _ => run 0 0 [50, 51, 52, 53, 54, 55, 56]
  | .writeCall _ _ => run 0 0 [50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 90, 91, 92, 93, 94, 95, 96, 97, 98]
  | .publish h _ => wireTrace run stack pos q (dataHeader q s h) ++
    run 0 0 [115, 116, 117, 118, 119]
  | .takeCall _ _ => run 0 0 [133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147]
  | .advance _ _ => run 0 0 [148, 149, 150]
  | .noFin => run 0 0 [69, 70, 71]
  | .finSent => run 0 0 [69, 70, 71, 72, 73]
  | .closeFull => run 0 0 [69, 70, 71, 72, 73, 74, 75, 76, 77]
  | .closeCall => run 0 0 [69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 90, 91, 92, 93, 94, 95, 96, 97, 98]
  | .closeDone => wireTrace run stack pos q (closeHeader s) ++
    run 0 0 [115, 116, 117, 118, 119, 120, 121, 151, 152]
  | .both => run 0 0 [83, 84, 85, 86, 87, 88, 89]
  | .one => run 0 0 [83, 84, 85]
  | .remote => run 0 0 [83, 84, 85, 86, 87]
  | .leave => run 0 0 [153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165]

end Libp2p.MplexEmit.X86_64
