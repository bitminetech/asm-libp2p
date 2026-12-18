import Models.MplexEmitARM64Segments
import Requirements.MplexEmitReceipts
namespace Libp2p.MplexEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)

def mplex_headerBase (b : Word) := b-1056
def chunk_takeBase (b : Word) := b-1008

def resume (b : Word) : Op → Word
  | .resetCall => b+344
  | .openCall => b+344
  | .writeCall _ _ => b+344
  | .takeCall _ _ => b+504
  | .closeCall => b+344
  | _ => b


def event (b base stack arg _dst receipt source out : Word) (q : Request) (s : Cursor) (site : Fin 142) : Observation :=
  let stream := base+word q.slot
  let access : List Access := match site.val with
    | 0 => [.write (stack) 8,.write (stack+8) 8]
    | 2 => [.write (stack+16) 8,.write (stack+16+8) 8]
    | 3 => [.write (stack+32) 8,.write (stack+32+8) 8]
    | 4 => [.write (stack+48) 8,.write (stack+48+8) 8]
    | 5 => [.write (stack+64) 8,.write (stack+64+8) 8]
    | 6 => [.write (stack+80) 8,.write (stack+80+8) 8]
    | 9 => [.read (arg+8) 8]
    | 10 => [.read (arg+16) 8,.read (arg+16+8) 8]
    | 15 => [.read (stream+24) 8]
    | 16 => [.read (stream+16) 8]
    | 39 => [.write (out) 1]
    | 44 => [.read (stream+88) 8]
    | 52 => [.read (base+s.head+8) 8]
    | 53 => [.read (base+s.head+16) 8]
    | 81 => [.write (stack+128) 8,.write (stack+128+8) 8]
    | 82 => [.write (stack+192) 8]
    | 86 => [.read (stack+192) 8]
    | 87 => [.read (stack+144) 8]
    | 89 => [.read (source) 1]
    | 90 => [.write (out) 1]
    | 93 => [.read (stack+168) 8]
    | 95 => [.read (source) 1]
    | 96 => [.write (out) 1]
    | 109 => [.read (source) 1]
    | 110 => [.write (out) 1]
    | 117 => [.read (stream+88) 8]
    | 120 => [.write (stack+128) 8,.write (stack+128+8) 8]
    | 121 => [.write (stack+144) 8,.write (stack+144+8) 8]
    | 126 => [.read (stack+136) 8]
    | 131 => [.write (stream+24) 8]
    | 133 => [.write (receipt) 8]
    | 135 => [.read (stack+80) 8,.read (stack+80+8) 8]
    | 136 => [.read (stack+64) 8,.read (stack+64+8) 8]
    | 137 => [.read (stack+48) 8,.read (stack+48+8) 8]
    | 138 => [.read (stack+32) 8,.read (stack+32+8) 8]
    | 139 => [.read (stack+16) 8,.read (stack+16+8) 8]
    | 140 => [.read (stack) 8,.read (stack+8) 8]
    | _ => []
  (b+word (4 * site.val),access)

def block (b base stack arg dst receipt : Word) (q : Request) (s : Cursor)
    (source out : Word) (path : List (Fin 142)) :=
  path.map (event b base stack arg dst receipt source out q s)

def walk (run : Word → Word → List Observation) (src dst : Word) (backward : Bool) :
    Nat → List Observation
  | 0 => []
  | n+1 => run src dst ++ walk run (if backward then src-1 else src+1) (dst+1) backward n

abbrev Block := Word → Word → List (Fin 142) → List Observation

def decimalTrace (run : Block) (stack : Word) (count : Nat) :=
  walk (fun src out => run src out [36, 37, 38, 39, 40, 41, 42]) 0 (stack+96) false count

def wireTrace (run : Block) (stack dst : Word) (q : Request) (header : Header) :=
  let first := bytes (key q header)
  let second := bytes header.length
  run 0 0 [86, 87, 88] ++
  walk (fun src out => run src out [89, 90, 91, 92]) (stack+152) dst false first.length ++
  run 0 0 [93, 94] ++
  walk (fun src out => run src out [95, 96, 97, 98]) (stack+176) (dst+word first.length) false second.length

def nameTrace (run : Block) (stack dst : Word) (q : Request) :=
  walk (fun src out => run src out [108, 109, 110, 111]) (stack+96+word (name q).length-1)
    (dst+Header.size q (openHeader q)) true (name q).length

def traceAt (b base stack arg dst receipt : Word) (q : Request) (e : Edge) : List Observation :=
  let s := e.cursor
  let run := block b base stack arg dst receipt q s
  let pos := dst + s.pos q
  match e.op with
  | .start => run 0 0 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
  | .normal => run 0 0 [17, 18]
  | .resetFull => run 0 0 [17, 18, 19, 20, 21]
  | .resetCall => run 0 0 [17, 18, 19, 20, 21, 22, 23, 24, 25, 77, 78, 79, 80, 81, 82, 83, 84, 85]
  | .resetDone => wireTrace run stack pos q (resetHeader s) ++
    run 0 0 [99, 100, 101, 102, 103, 104, 105, 106]
  | .ready => run 0 0 [26, 27]
  | .openFull => run 0 0 [26, 27, 28, 29, 30]
  | .openCall => run 0 0 [26, 27, 28, 29, 30, 31, 32, 33, 34, 35] ++ decimalTrace run stack (name q).length ++
    run 0 0 [43, 77, 78, 79, 80, 81, 82, 83, 84, 85]
  | .openDone => wireTrace run stack pos q (openHeader q) ++
    run 0 0 [99, 100, 107] ++ nameTrace run stack pos q ++ run 0 0 [112, 113]
  | .empty => run 0 0 [44, 45, 46]
  | .dataFull _ _ => run 0 0 [44, 45, 46, 47, 48, 49]
  | .writeCall _ _ => run 0 0 [44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 77, 78, 79, 80, 81, 82, 83, 84, 85]
  | .publish h _ => wireTrace run stack pos q (dataHeader q s h) ++
    run 0 0 [99, 100, 101, 102]
  | .takeCall _ _ => run 0 0 [114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125]
  | .advance _ _ => run 0 0 [126, 127, 128]
  | .noFin => run 0 0 [60, 61]
  | .finSent => run 0 0 [60, 61, 62, 63]
  | .closeFull => run 0 0 [60, 61, 62, 63, 64, 65, 66]
  | .closeCall => run 0 0 [60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 77, 78, 79, 80, 81, 82, 83, 84, 85]
  | .closeDone => wireTrace run stack pos q (closeHeader s) ++
    run 0 0 [99, 100, 101, 102, 103, 104, 129, 130]
  | .both => run 0 0 [71, 72, 73, 74, 75, 76]
  | .one => run 0 0 [71, 72]
  | .remote => run 0 0 [71, 72, 73, 74]
  | .leave => run 0 0 [131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141]

end Libp2p.MplexEmit.ARM64
