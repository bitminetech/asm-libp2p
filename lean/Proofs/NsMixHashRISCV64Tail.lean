import Proofs.NsMixHashRISCV64Jump

noncomputable section
namespace Libp2p.NsMixHash.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open VarintLength.RISCV64 (Encoding Site)
open MplexHeader.RISCV64 (jumpOffset jumpWord)

variable {b : Addr} {d : Relocation} {s t : CPU} {m n : Machine}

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


theorem frameLink (e : Entry b d s m) (u v : CPU) (r : Ready b d s u)
    (frame : FrameResult u v) (slot : u.mem.read64 ((buffers b d s).pack+8) = s.reg 1) :
    Frame (buffers b d s) s.mem.read8 v.mem.read8 ∧
    (∀ j : Nat, j < 32 → v.mem.read8 ((buffers b d s).transcript + word (24+j)) = s.mem.read8 ((buffers b d s).key + word j)) ∧
    TextFrame b s v ∧
    v.mem.read64 ((buffers b d s).pack+8) = s.reg 1 ∧
    Allowed v (.read ((buffers b d s).pack+8) .double) := by
  have g := e.valid
  have stack : callerStack u = (buffers b d s).child := by
    unfold callerStack entryStack
    rw [r.sp]; rfl
  have key : callerOutput u = (buffers b d s).state := by
    unfold callerOutput
    rw [r.key]; rfl
  unfold FrameResult at frame
  rw [stack,key] at frame
  have span : Crypto.ARM64.Imported.CellsOnRange v.mem u.mem ((buffers b d s).pack + word 8) 8 := by
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have free := g.localFree _ (g.localAt (8+j) (by change 8+j < 16; omega))
    exact frame _ free.2 free.1
  have read : v.mem.canRead ((buffers b d s).pack+8) 8 = true :=
    (Crypto.ARM64.Imported.canRead_cells_eq _ _ _ _ span).trans (r.stable.read _ _
      (Crypto.ARM64.Imported.caller_region_read _ _ g.localValid
        (fun a ha => e.access.stackRead a (g.inLocal a ha)) 8 8 (by change 8+8 ≤ 16; decide)))
  have ram := localRAM e 8 (by decide) (by decide)
  refine ⟨r.stable.thenCall g ?_,retained g r.packed ?_,?_, (cell64 (fun i => span _ i.isLt)).trans slot,
    ram,(Bool.and_eq_true _ _).mpr ⟨beq_iff_eq.mpr ram.2,read⟩⟩
  · intro p k c
    unfold Arm64.Memory.read8
    rw [frame _ c k]
  · intro p k c
    unfold Arm64.Memory.read8
    rw [frame _ c k]
  · intro j hj
    have free := g.codeAt j hj
    exact (frame _ (fun x => free.2 (g.inChild _ x)) free.1).trans (r.stable.frame _ free.2 (g.away g.wrapper g.inputText j hj))

theorem epilogue (e : Entry b d s m) (board : ScalarBoard n) (view : StateAgrees n t)
    (code : TextFrame b s t) (pc : t.pc = b+40) (stack : t.reg 2 = (buffers b d s).pack)
    (keep : preserved s t) (slot : t.mem.read64 ((buffers b d s).pack+8) = s.reg 1)
    (allowed : Allowed t (.read ((buffers b d s).pack+8) .double)) :
    ∃ z l, Segment b d (buffers b d s) 11 t n 14 z l ∧ z.mem = t.mem ∧
      z.reg 2 = s.reg 2 ∧ z.pc = s.reg 1 ∧ z.reg 1 = s.reg 1 ∧
      z.reg 10 = t.reg 10 ∧ preserved s z := by
  obtain ⟨a,fa⟩ := fetch_step e code board view 11 (by decide) pc (by
    change [Access.read (t.reg 2+8) .double] = _
    rw [stack]; rfl) (by
    intro acc ha
    obtain rfl := List.mem_singleton.mp ha
    exact allowed)
  let u := retire d 11 t
  have ue : u = (t.advance 2).put 1 (t.mem.read64 (t.reg 2+8)) := rfl
  have up : u.pc = b+42 := by rw [ue,pc_put,pc_advance,pc,BitVec.add_assoc]; rfl
  have um : u.mem = t.mem := by rw [ue,memory_put,memory_advance]
  have ur : u.reg 1 = s.reg 1 := by rw [ue,reg_put,stack,slot]; rfl
  have us : u.reg 2 = (buffers b d s).pack := by simpa [ue] using stack
  have uk : preserved s u := by rw [ue]; exact preservePut _ _ _ _ _ (by decide) keep
  have uc : TextFrame b s u := by unfold TextFrame; rw [um]; exact code
  have ab := board.of_system fa.system
  obtain ⟨x,fx⟩ := fetch_step e uc ab fa.agrees 12 (by decide) up rfl (by intro _ h; cases h)
  let v := retire d 12 u
  have ve : v = (u.advance 2).put 2 (u.reg 2+16) := rfl
  have vp : v.pc = b+44 := by rw [ve,pc_put,pc_advance,up,BitVec.add_assoc]; rfl
  have vm : v.mem = t.mem := by rw [ve,memory_put,memory_advance,um]
  have vc : TextFrame b s v := by unfold TextFrame; rw [vm]; exact code
  have vr : v.reg 1 = s.reg 1 := by simpa [ve] using ur
  have vk : preserved s v := by rw [ve]; exact preservePut _ _ _ _ _ (by decide) uk
  obtain ⟨l,fl⟩ := fetch_step e vc (ab.of_system fx.system) fx.agrees 13 (by decide) vp rfl
    (by intro _ h; cases h)
  refine ⟨retire d 13 v,l,.snoc (.snoc (.snoc .start fa) fx) fl,vm,?_,?_,vr,?_,vk⟩
  · change v.reg 2 = _
    rw [ve,reg_put,us]
    exact BitVec.sub_add_cancel _ _
  · change v.reg 1 &&& ~~~(1 : Addr) = _
    rw [vr]
    exact aligned_return _ e.returnAligned
  · change v.reg 10 = _
    rw [ve,reg_put]; simp [ue]


end Libp2p.NsMixHash.RISCV64
