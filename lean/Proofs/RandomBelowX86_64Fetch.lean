import Models.RandomBelowX86_64Trace
import Proofs.RandomBlockBounds

namespace Libp2p.RandomBelow.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64 byteView_write64 platformState savedReg)
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

variable {b : Val} {d : Relocation} {s t : Cpu}

theorem fetch_step {q : Layout} (i : Nat) (h : i < offsets.length)
    (pc : t.rip = b + word offsets[i]!) (live : t.ms = none)
    (code : codeAt b d t.mem)
    (obs : operands (instructions d)[i]! t = some (touches q i)) :
    Fetched b d q i t := by
  refine ⟨h,pc,live,code,?_,obs⟩
  · have map := congrArg (fun l : List (Option Instr) => l[i]?) (image_decode d)
    have fit : i < (instructions d).length := h
    simp only [List.getElem?_map,List.getElem?_eq_getElem h,List.getElem?_eq_getElem fit,
      Option.map_some] at map
    simpa only [getElem!_pos, h, fit] using Option.some.inj map


end Libp2p.RandomBelow.X86_64
