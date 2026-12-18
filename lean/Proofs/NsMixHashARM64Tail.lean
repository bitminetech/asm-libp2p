import Proofs.NsMixHashARM64Jump

namespace Libp2p.NsMixHash.ARM64
open Arm64
open Crypto.ARM64.Imported
variable {b : Word} {d : Relocation} {s t : State}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000



set_option maxRecDepth 3000

theorem frameLink (e : Entry b d s) (u v : State) (r : Ready b d s u)
    (ret : Returned (sha b d) u v (material s.mem (s.readReg64 .x1) (s.readReg64 .x0)))
    (slots : restoredSlots s u (buffers b d s).pack) :
    Frame (buffers b d s) s.mem.read8 v.mem.read8 ∧
    (∀ j : Nat, j < 32 → v.mem.read8 ((buffers b d s).transcript + word (24+j)) = s.mem.read8 ((buffers b d s).key + word j)) ∧
    TextFrame b d s v ∧
    restoredSlots s v (buffers b d s).pack ∧
    v.mem.canRead ((buffers b d s).pack + 0) 8 = true ∧
    v.mem.canRead ((buffers b d s).pack + 8) 8 = true := by
  obtain ⟨_,_,_,_,_,_,_,_,frame,_⟩ := ret
  have g := e.valid
  have eq (a : Word) (k : ¬(buffers b d s).state.Contains a)
      (c : ¬(buffers b d s).child.Contains a) : v.mem.cells a = u.mem.cells a := by
    apply frame
    · unfold entryStack
      rw [r.sp]
      exact caller_outside_delta _ g.below _ c
    · rw [r.key]
      exact caller_outside_delta _ g.key _ k
  have span (n : Nat) (hn : n+8 ≤ 16) :
      CellsOnRange v.mem u.mem ((buffers b d s).pack + word n) 8 := by
    intro j hj
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    have free := g.localFree _ (g.localAt (n+j) (by change n+j < 16; omega))
    exact eq _ free.1 free.2
  have read (n : Nat) (hn : n+8 ≤ 16) : v.mem.canRead ((buffers b d s).pack + word n) 8 = true :=
    (canRead_cells_eq _ _ _ _ (span n hn)).trans (r.stable.read _ _ (caller_region_read _
      _ g.localValid (fun a ha => e.access.stackRead a (g.inLocal a ha)) n 8 hn))
  refine ⟨r.stable.thenCall g ?_,retained g r.packed ?_,?_,⟨?_,?_⟩,read 0 (by decide),read 8 (by decide)⟩
  · intro a k c
    unfold Memory.read8
    rw [eq _ k c]
  · intro a k c
    unfold Memory.read8
    rw [eq _ k c]
  · intro a ha
    have away := fun x => g.stackText a ⟨x,ha⟩
    exact (eq a (fun x => g.keyText _ ⟨x,ha⟩) (fun x => away (g.inChild a x))).trans
      (r.stable.frame a away (fun hit => g.inputText _ ⟨g.inTemp _ hit,ha⟩))
  · exact (cell64 (fun i => span 0 (by decide) _ i.isLt)).trans slots.1
  · exact (cell64 (fun i => span 8 (by decide) _ i.isLt)).trans slots.2

theorem restoreNV (s t : State) (p : Word) (h : kept s t) :
    nonvolatile ((((t.writeReg64 .sp p).writeReg64 .x29 (s.readReg64 .x29)).writeReg64
      .lr (s.readReg64 .lr)).advancePC) = nonvolatile s := by
  apply funext
  rintro ⟨i,hi⟩
  interval_cases i
  · exact Eq.trans (by rfl) (h.2 0)
  · exact Eq.trans (by rfl) (h.2 1)
  · exact Eq.trans (by rfl) (h.2 2)
  · exact Eq.trans (by rfl) (h.2 3)
  · exact Eq.trans (by rfl) (h.2 4)
  · exact Eq.trans (by rfl) (h.2 5)
  · exact Eq.trans (by rfl) (h.2 6)
  · exact Eq.trans (by rfl) (h.2 7)
  · exact Eq.trans (by rfl) (h.2 8)
  · exact Eq.trans (by rfl) (h.2 9)
  · exact Eq.trans (by rfl) (h.2 10)
  · rfl
  · rfl

theorem epilogue (e : Entry b d s) (code : TextFrame b d s t)
    (live : t.status = .Running) (pc : t.pc = b+28)
    (stack : t.sp = (buffers b d s).pack) (preserve : kept s t)
    (slots : restoredSlots s t (buffers b d s).pack)
    (r0 : t.mem.canRead ((buffers b d s).pack+0) 8 = true)
    (r1 : t.mem.canRead ((buffers b d s).pack+8) 8 = true) :
    ∃ z, Segment b d (buffers b d s) 7 t 9 z ∧ z.mem = t.mem ∧
      z.sp = s.sp ∧ z.pc = s.readReg64 .lr ∧ z.status = .Running ∧
      z.readReg64 .x0 = t.readReg64 .x0 ∧ nonvolatile z = nonvolatile s ∧
      returnStable z = returnStable s := by
  let y := retire d 7 t
  have fa := fetch_step e 7 (by decide) pc live code (by
    change pair false t.sp = _
    rw [stack]; rfl)
  have align : t.spAligned = true := by
    apply (sp_alignment _).mpr
    rw [stack]; exact e.valid.packAligned
  have sp : t.sp + 16#64 = s.sp := by
    rw [stack]
    exact BitVec.sub_add_cancel _ _
  have slots0 : t.mem.read64 t.sp = s.readReg64 .x29 := by
    rw [stack]; simpa using slots.1
  have slots1 : t.mem.read64 (t.sp+8#64) = s.readReg64 .lr := by rw [stack]; exact slots.2
  have yEq : y = (((t.writeReg64 .sp s.sp).writeReg64 .x29
      (s.readReg64 .x29)).writeReg64 .lr (s.readReg64 .lr)).advancePC := by
    unfold y
    rw [effect7 _ _ align (by rw [stack]; simpa using r0) (by rw [stack]; exact r1),
      sp,slots0,slots1]
  have yp : y.pc = b+32 := by
    rw [yEq,pc_advance]
    change t.pc + _ = _
    rw [pc,BitVec.add_assoc]; rfl
  have ym : y.mem = t.mem := by rw [yEq]; rfl
  have yl : y.status = .Running := by rw [yEq]; exact live
  have yc : TextFrame b d s y := by intro p hp; rw [ym]; exact code p hp
  have fy := fetch_step e 8 (by decide) yp yl yc (by rfl)
  have ynv : nonvolatile y = nonvolatile s := by rw [yEq]; exact restoreNV _ _ _ preserve
  have yr : returnStable y = returnStable s := by simpa [yEq,Reg.x29,Reg.lr] using preserve.1
  refine ⟨retire d 8 y,.snoc (.snoc .start fa) fy,?_,?_,?_,?_,?_,?_,?_⟩ <;> rw [effect8]
  · exact ym
  · rw [yEq]; rfl
  · exact congrFun ynv 12
  · exact yl
  · rw [yEq]; rfl
  · exact ynv
  · exact (retStable_pc _ _).trans yr


end Libp2p.NsMixHash.ARM64
