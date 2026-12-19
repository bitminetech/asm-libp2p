import Models.ShuffleRISCV64Call
import Proofs.ShuffleRISCV64Grants

noncomputable section
namespace Libp2p.Shuffle.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort

variable {b : Word} {d r f : Relocation} {s t : CPU} {m a : Machine}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000

theorem invoke (e : Entry b d r f s m) (p : Ready b d r f s t)
    (board : ScalarBoard a) (view : StateAgrees a t)
    (n : Nat) (h : t.mem.read64 (buffers b d r f s).sp = word n) :
    ∃ v c, Draw b d r f t a v c ∧ CallSafe b d r f t a v c ∧
      RandomBelow.RISCV64.ABI t v a c ∧
      Delta (buffers b d r f s).DrawWrites t.mem v.mem ∧
      v.mem.read64 (buffers b d r f s).sp = word (chosen (buffers b d r f s) t.mem n) ∧
      (buffers b d r f s).counter v.mem = (buffers b d r f s).counter t.mem + 1 := by
  have entry := p.call e board view
  obtain ⟨u,j,w,k,v,c,run,safe,_,ok,abi,frame,cells,read,write⟩ :=
    RandomBelow.RISCV64.verifiedForShuffle entry
  have agree := ok.2
  rw [p.layout] at agree frame cells
  refine ⟨v,c,⟨u,j,w,k,run⟩,⟨entry,u,j,w,k,run,safe⟩,abi,?_,
    agree.1.trans (selection _ _ h),agree.2.2⟩
  refine ⟨?_,read,write⟩
  intro a off
  exact cells a (fun x => off (.inl (.inl x))) (fun x => off (.inl (.inr x)))
    (fun x => off (.inr (.inl x))) (fun x => off (.inr (.inr x)))

end Libp2p.Shuffle.RISCV64
