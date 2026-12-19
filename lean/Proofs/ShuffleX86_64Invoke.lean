import Models.ShuffleX86_64Call
import Proofs.ShuffleX86_64Grants

namespace Libp2p.Shuffle.X86_64
open X86 Crypto.X86_64

variable {b : Word} {d r f : Relocation} {s t : Cpu}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000

theorem view_delta (q : Layout) (x y : Mem) (h : RandomBelow.Frame q.inner x.read y.read) :
    Delta q.DrawWrites (byteView x) (byteView y) := by
  constructor
  · intro p off
    have same := h p (fun a => off (.inl (.inl a))) (fun a => off (.inl (.inr a)))
      (fun a => off (.inr (.inl a))) (fun a => off (.inr (.inr a)))
    simp only [byteView,Arm64.Memory.ofFn,same]
  · intro p n
    induction n generalizing p with
    | zero => exact id
    | succ n ih =>
      have z := ih (p+1)
      simp only [Arm64.Memory.canRead,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,
        Arm64.Memory.isLazyFree,Arm64.Memory.perm,byteView,Arm64.Memory.ofFn] at z ⊢
      simp_all
  · intro p n
    induction n generalizing p with
    | zero => exact id
    | succ n ih =>
      have z := ih (p+1)
      simp only [Arm64.Memory.canWrite,Arm64.Memory.allPerm,Arm64.Memory.perm,byteView,Arm64.Memory.ofFn] at z ⊢
      simp_all

theorem invoke (e : Entry b d r f s) (p : Ready b d r f s t)

    (n : Nat) (h : (byteView t.mem).read64 (buffers b d r f s).sp = word n) :
    ∃ v, Draw b d r f t v ∧ CallSafe b d r f t v ∧
      RandomBelow.X86_64.ABI t v ∧
      Delta (buffers b d r f s).DrawWrites (byteView t.mem) (byteView v.mem) ∧
      (byteView v.mem).read64 (buffers b d r f s).sp = word (chosen (buffers b d r f s) (byteView t.mem) n) ∧
      (buffers b d r f s).counter (byteView v.mem) = (buffers b d r f s).counter (byteView t.mem) + 1 := by
  have entry := p.call e
  obtain ⟨u,w,v,run,safe,_,ok,abi,frame⟩ :=
    RandomBelow.X86_64.verified entry
  have agree := ok.2
  rw [p.layout] at agree frame
  refine ⟨v,⟨u,w,run⟩,⟨entry,u,w,run,safe⟩,abi,?_,
    agree.1.trans (selection _ _ h),agree.2.2⟩
  exact view_delta _ _ _ frame

end Libp2p.Shuffle.X86_64
