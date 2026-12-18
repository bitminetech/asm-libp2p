import Models.RandomBlockARM64Trace
import Proofs.RandomBlockARM64Grants
import Proofs.RandomBlockBounds

namespace Libp2p.RandomBlock.ARM64
open Arm64
open Crypto.ARM64.Imported
variable {b : Word} {d : Relocation} {s t : State}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000

theorem decoded (d : Relocation) (i : Nat) (h : i < 21) :
    decode (words d)[i]! = some (instructions d)[i]! := by
  have map := congrArg (fun l : List (Option Instr) => l[i]?) (image_decode d)
  have fit : i < (instructions d).length := h
  have bound : i < (words d).length := h
  simp only [List.getElem?_map,List.getElem?_eq_getElem bound,List.getElem?_eq_getElem fit,
    Option.map_some] at map
  simpa only [getElem!_pos, bound, fit] using Option.some.inj map

def TextFrame (b : Word) (d : Relocation) (s t : State) : Prop :=
  ∀ a, (buffers b d s).wrapper.Contains a → t.mem.cells a = s.mem.cells a

theorem fetch_step (e : Entry b d s) (i : Nat) (h : i < 21)
    (pc : t.pc = b + word (4*i)) (live : t.status = .Running)
    (frame : TextFrame b d s t)
    (obs : dataAccesses (instructions d)[i]! t = touches (buffers b d s) i) :
    Fetched b d (buffers b d s) i t := by
  have cells : CellsOnRange t.mem s.mem (b + word (4*i)) 4 := by
    intro n hn
    apply frame
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ e.valid.wrapper _ (by change 4*i+n < 84; omega)
  obtain ⟨align,exec,bytes⟩ := e.code ⟨i,h⟩
  have rd := (read32_of_cells (m := t.mem) (before := s.mem)
    (p := b + word (4*i)) (fun j => cells _ j.isLt)).trans bytes
  refine ⟨h,pc,live,?_,?_,?_,?_,obs⟩ <;> rw [pc]
  · exact align
  · exact (canExec_cells_eq _ _ _ _ cells).trans exec
  · exact rd
  · rw [rd]; exact decoded d i h

theorem text (e : Entry b d s) (h : Rest (buffers b d s) s.mem t.mem) :
    TextFrame b d s t := fun a ha => h.frame _ (fun hit => e.valid.stackText a ⟨hit,ha⟩)
      (fun hit => e.valid.inputText a ⟨e.valid.inCount _ hit,ha⟩)

theorem sp_alignment (s : State) : s.spAligned = true ↔ s.sp.toNat % 16 = 0 := by
  simp only [State.spAligned, beq_iff_eq]
  constructor
  · intro h
    have natural := congrArg BitVec.toNat h
    simpa [BitVec.toNat_and, ← Nat.and_two_pow_sub_one_eq_mod (n := 4)] using natural
  · intro h
    apply BitVec.eq_of_toNat_eq
    simpa [BitVec.toNat_and, ← Nat.and_two_pow_sub_one_eq_mod (n := 4)] using h


end Libp2p.RandomBlock.ARM64
