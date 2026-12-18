import Proofs.RandomBelowRISCV64Setup
import Proofs.RandomBelowStore

noncomputable section
namespace Libp2p.RandomBelow.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort

variable {b : Word} {d r : Relocation} {s t : CPU} {m a : Machine}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000

private theorem aligned_return (addr : Addr) (even : addr.toNat % 2 = 0) : addr &&& ~~~(1 : Addr) = addr := by
  have bit0 : addr &&& (1 : Addr) = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change addr.toNat &&& (2^1-1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact even
  have ones : (1 : Addr) ||| ~~~(1 : Addr) = BitVec.allOnes 64 := by decide
  calc
    addr &&& ~~~(1 : Addr) = (addr &&& (1 : Addr)) ||| (addr &&& ~~~(1 : Addr)) := by
      rw [bit0]
      exact BitVec.zero_or.symm
    _ = addr &&& ((1 : Addr) ||| ~~~(1 : Addr)) := BitVec.and_or_distrib_left.symm
    _ = addr := by rw [ones, BitVec.and_allOnes]


theorem keepText (h : Text b d s) (same : TextFrame b s t) : Text b d t := by
  refine ⟨h.span,?_,h.wrapperAligned,h.wrapperRAM,?_,h.drawAligned⟩
  · intro i hi
    refine Eq.trans ?_ (h.code i hi)
    unfold Arm64.Memory.read8
    rw [same i hi]
  · exact (Crypto.ARM64.Imported.canExec_cells_eq _ _ _ _ same).trans h.wrapperExec

theorem effect20 (d : Relocation) (s : CPU) :
    retire d 20 s = (s.advance 4).write (s.mem.write64 (s.reg 11+0) (s.reg 7)) := rfl

theorem epilogue (e : Entry b d r s m) (board : ScalarBoard a) (view : StateAgrees a t)
    (code : Text b d t) (pc : t.pc = b+56) (stack : t.reg 2 = (buffers b d r s).pack)
    (keep : preserved s t) (slot : t.mem.read64 ((buffers b d r s).pack+40) = s.reg 1)
    (ptr : t.reg 11 = (buffers b d r s).slot)
    (rem : t.reg 7 = index (buffers b d r s) s.mem)
    (can : t.mem.canWrite (buffers b d r s).slot 8 = true)
    (read : t.mem.canRead ((buffers b d r s).pack+40) 8 = true) :
    ∃ z l, Segment b d (buffers b d r s) 20 t a 24 z l ∧
      z.mem = t.mem.write64 (buffers b d r s).slot (index (buffers b d r s) s.mem) ∧
      z.reg 2 = s.reg 2 ∧ z.pc = s.reg 1 ∧ z.reg 1 = s.reg 1 ∧
      z.reg 10 = t.reg 10 ∧ preserved s z := by
  let q := buffers b d r s
  obtain ⟨a1,f⟩ := fetch_step (q := q) (t := t) code (fun _ _ => rfl) board view 20
    (by decide) pc (by
      change [Access.write (t.reg 11 + 0#64) .double] = _
      rw [ptr,BitVec.add_zero];rfl) (by
      intro acc ha
      obtain rfl := List.mem_singleton.mp ha
      exact ⟨⟨e.slotRAM,e.valid.aligned⟩,(Bool.and_eq_true _ _).mpr ⟨beq_iff_eq.mpr e.valid.aligned,can⟩⟩)
  obtain ⟨w,step⟩ : ∃ w, w = retire d 20 t := ⟨_,rfl⟩
  have sg : Segment b d q 20 t a 21 w a1 := by rw [step];exact .snoc .start f
  have we := step.trans (effect20 d t)
  have wm : w.mem = t.mem.write64 q.slot (index q s.mem) := by
    rw [we,memory_write,ptr,rem,show ∀ i : Word, i+0 = i from fun _ => BitVec.add_zero _]
  have wp : w.pc = b+60 := by rw [we,pc_write,pc_advance,pc,BitVec.add_assoc]; rfl
  have ws : w.reg 2 = q.pack := by rw [we,reg_write,reg_advance];exact stack
  have wc : TextFrame b t w := by unfold TextFrame;rw [wm];exact e.valid.afterText _ _
  have wk : preserved s w := by rw [we];exact keep
  have wo : w.reg 10 = t.reg 10 := by rw [we];rfl
  have link : w.mem.read64 (q.pack+40) = s.reg 1 := by
    rw [wm];exact (e.valid.afterWord _ _ 40 (by decide : 40+8 ≤ 48)).trans slot
  have allowed : RandomBlock.RISCV64.Allowed w (.read (q.pack+40) .double) := by
    have h := accessAt e.localRAM e.localAligned 40 (by decide) (by decide)
    refine ⟨h,(Bool.and_eq_true _ _).mpr ⟨beq_iff_eq.mpr h.2,?_⟩⟩
    change w.mem.canRead (q.pack+40) 8 = true
    rw [wm];exact (e.valid.afterRead _ _ 40 (by decide : 40+8 ≤ 48)).trans read
  obtain ⟨a2,fa⟩ := fetch_step (q := q) (t := w) code wc (board.of_system sg.system) (sg.view view) 21 (by decide) wp (by
    change [Access.read (w.reg 2+40) .double] = _
    rw [ws]; rfl) (by
    intro acc ha
    obtain rfl := List.mem_singleton.mp ha
    exact allowed)
  let u := retire d 21 w
  have ue : u = (w.advance 2).put 1 (w.mem.read64 (w.reg 2+40)) := rfl
  have up : u.pc = b+62 := by rw [ue,pc_put,pc_advance,wp,BitVec.add_assoc]; rfl
  have um : u.mem = w.mem := by rw [ue,memory_put,memory_advance]
  have ur : u.reg 1 = s.reg 1 := by rw [ue,reg_put,ws,link]; rfl
  have us : u.reg 2 = (buffers b d r s).pack := by simpa [ue] using ws
  have uk : preserved s u := by rw [ue]; exact RandomBlock.RISCV64.preservePut _ _ _ _ _ (by decide) wk
  have uc : TextFrame b t u := by unfold TextFrame; rw [um]; exact wc
  have ab := (board.of_system sg.system).of_system fa.system
  obtain ⟨x,fx⟩ := fetch_step (q := q) code uc ab fa.agrees 22 (by decide) up rfl (by intro _ h; cases h)
  let v := retire d 22 u
  have ve : v = (u.advance 2).put 2 (u.reg 2+48) := rfl
  have vp : v.pc = b+64 := by rw [ve,pc_put,pc_advance,up,BitVec.add_assoc]; rfl
  have vm : v.mem = w.mem := by rw [ve,memory_put,memory_advance,um]
  have vc : TextFrame b t v := by unfold TextFrame; rw [vm]; exact wc
  have vr : v.reg 1 = s.reg 1 := by simpa [ve] using ur
  have vk : preserved s v := by rw [ve]; exact RandomBlock.RISCV64.preservePut _ _ _ _ _ (by decide) uk
  obtain ⟨l,fl⟩ := fetch_step (q := q) code vc (ab.of_system fx.system) fx.agrees 23 (by decide) vp rfl
    (by intro _ h; cases h)
  refine ⟨retire d 23 v,l,.snoc (.snoc (.snoc sg fa) fx) fl,vm.trans wm,?_,?_,vr,?_,vk⟩
  · change v.reg 2 = _
    rw [ve,reg_put,us]
    exact BitVec.sub_add_cancel _ _
  · change v.reg 1 &&& ~~~(1 : Addr) = _
    rw [vr]
    exact aligned_return _ e.returnAligned
  · change v.reg 10 = _
    rw [ve,reg_put]; simpa [ue] using wo



end Libp2p.RandomBelow.RISCV64
