import Proofs.ShuffleX86_64Start
import X86.Theorems

namespace Libp2p.Shuffle.X86_64
open X86 Crypto.X86_64

variable {b : Word} {d r f : Relocation} {s t : Cpu}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000


variable {v : Cpu}

theorem finish (e : Entry b d r f s) (h : Inv b d r f s t) (pc : t.rip = b+89) :
    ∃ v, Segment b d (buffers b d r f s).fixed 22 t 25 v ∧
      v.mem = t.mem ∧ v.regs.rax = 0 ∧ RandomBelow.X86_64.ABI s v := by
  let q := buffers b d r f s
  have code := e.text (t := t) h.stable

  have f : Fetched b d q.fixed 22 t := fetch_step 22 (by decide) pc h.live code rfl
  let u := execute d 22 t
  have ue : u = _ := effect22 d t h.live
  have up : u.rip = b+96 := by rw [ue];change t.rip+7 = _;rw [pc,BitVec.add_assoc];rfl
  have l : u.ms = none := by rw [ue];exact h.live
  have um : u.mem = t.mem := by rw [ue];rfl
  have g : Fetched b d q.fixed 23 u := fetch_step 23 (by decide) up l (by rw [um];exact code) rfl
  let y := execute d 23 u
  have ye : y = _ := effect23 d u l
  have live : y.ms = none := by rw [ye];exact l
  have sp : y.regs.rsp = s.regs.rsp := by
    rw [ye,ue]; change t.regs.rsp+40 = _
    rw [h.sp];exact BitVec.sub_add_cancel _ _
  have ym : y.mem = t.mem := by rw [ye];exact um
  have ypos : y.rip = b+100 := by
    rw [ye];change u.rip+4 = _;rw [up,BitVec.add_assoc];rfl
  have link : y.mem.readSize .q y.regs.rsp = returningTo s := by
    rw [byteView_read64,ym,sp,show s.regs.rsp = q.sp+40 from (BitVec.sub_add_cancel _ _).symm]
    exact h.link
  have ret : Fetched b d q.fixed 24 y := fetch_step 24 (by decide) ypos live (by rw [ym];exact code) (by
    change some [Crypto.ARM64.Imported.DataAccess.mk false y.regs.rsp 8] = _
    rw [sp]
    change _ = some [Crypto.ARM64.Imported.DataAccess.mk false (s.regs.rsp - 40 + 40) 8]
    rw [BitVec.sub_add_cancel])
  obtain ⟨regs,mem,ip,run,plat⟩ := RandomBelow.X86_64.leave y live (by rw [link];exact e.returnCanonical)
  refine ⟨step ⟨.ret,1⟩ y,.snoc (.snoc (.snoc .start f) g) ret,mem.trans ym,?_,
    ⟨plat.trans ?_,?_⟩,ip.trans link,?_,run⟩
  · rw [regs,ye,ue];rfl
  · rw [ye,ue];exact h.nv.1
  · intro i
    refine Eq.trans ?_ (h.nv.2 i)
    rw [regs,ye,ue];interval_cases i <;> rfl
  · rw [regs,sp]

end Libp2p.Shuffle.X86_64
