import Models.RandomBelowARM64Trace
import Proofs.RandomBlockBounds

namespace Libp2p.RandomBelow.ARM64
open Arm64
open Crypto.ARM64.Imported
variable {b : Word} {d : Relocation} {s t : State}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000

theorem decoded (d : Relocation) (i : Nat) (h : i < 23) :
    decode (words d)[i]! = some (instructions d)[i]! := by
  have map := congrArg (fun l : List (Option Instr) => l[i]?) (image_decode d)
  have fit : i < (instructions d).length := h
  have bound : i < (words d).length := h
  simp only [List.getElem?_map,List.getElem?_eq_getElem bound,List.getElem?_eq_getElem fit,
    Option.map_some] at map
  simpa only [getElem!_pos, bound, fit] using Option.some.inj map

theorem fetch_step {q : Layout} (i : Nat) (h : i < 23)
    (pc : t.pc = b + word (4*i)) (live : t.status = .Running)
    (code : loaded b d t.mem)
    (obs : dataAccesses (instructions d)[i]! t = touches q i) :
    Fetched b d q i t := by
  obtain ⟨aligned,ex,bytes⟩ := code ⟨i,h⟩
  refine ⟨h,pc,live,?_,?_,?_,?_,obs⟩ <;> rw [pc]
  · exact aligned
  · exact ex
  · exact bytes
  · rw [bytes]; exact decoded d i h

end Libp2p.RandomBelow.ARM64
