import Models.ShuffleARM64Call
import Proofs.ShuffleARM64Grants

namespace Libp2p.Shuffle.ARM64
open Arm64 Crypto.ARM64.Imported

variable {b : Word} {d r f : Relocation} {s t : State}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000

theorem invoke (e : Entry b d r f s) (p : Ready b d r f s t)

    (n : Nat) (h : t.mem.read64 (buffers b d r f s).sp = word n) :
    ∃ v, Draw b d r f t v ∧ CallSafe b d r f t v ∧
      RandomBelow.ARM64.ABI t v ∧
      Delta (buffers b d r f s).DrawWrites t.mem v.mem ∧
      v.mem.read64 (buffers b d r f s).sp = word (chosen (buffers b d r f s) t.mem n) ∧
      (buffers b d r f s).counter v.mem = (buffers b d r f s).counter t.mem + 1 := by
  have entry := p.call e
  obtain ⟨u,w,v,run,safe,_,ok,abi,frame,cells,read,write⟩ :=
    RandomBelow.ARM64.verifiedForShuffle entry
  have agree := ok.2
  rw [p.layout] at agree frame cells
  refine ⟨v,⟨u,w,run⟩,⟨entry,u,w,run,safe⟩,abi,?_,
    agree.1.trans (selection _ _ h),agree.2.2⟩
  refine ⟨?_,read,write⟩
  intro a off
  exact cells a (fun x => off (.inl (.inl x))) (fun x => off (.inl (.inr x)))
    (fun x => off (.inr (.inl x))) (fun x => off (.inr (.inr x)))

end Libp2p.Shuffle.ARM64
