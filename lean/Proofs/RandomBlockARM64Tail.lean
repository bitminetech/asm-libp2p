import Proofs.RandomBlockARM64Jump

namespace Libp2p.RandomBlock.ARM64
open Arm64
open Crypto.ARM64.Imported
variable {b : Word} {d : Relocation} {s t : State}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000



set_option maxRecDepth 3000

theorem frameLink (e : Entry b d s) (u v : State) (r : Ready b d s u)
    (ret : Returned (sha b d) u v)
    (slots : restoredSlots s u (buffers b d s).pack) :
    Frame (buffers b d s) s.mem.read8 v.mem.read8 ∧
    v.mem.read64 ((buffers b d s).drbg + 32) = nextCount (buffers b d s) s.mem ∧
    TextFrame b d s v ∧
    restoredSlots s v (buffers b d s).pack ∧
    v.mem.canRead ((buffers b d s).pack + 64) 8 = true ∧
    v.mem.canRead ((buffers b d s).pack + 72) 8 = true := by
  obtain ⟨_,_,_,_,_,_,_,_,frame,_⟩ := ret
  have g := e.valid
  have eq (a : Word) (k : ¬(buffers b d s).state.Contains a)
      (c : ¬(buffers b d s).child.Contains a) : v.mem.cells a = u.mem.cells a := by
    apply frame
    · unfold entryStack
      rw [r.sp]
      exact caller_outside_delta _ g.below _ c
    · rw [r.dst]
      exact caller_outside_delta _ g.dst _ k
  have span (n : Nat) (hn : n+8 ≤ 80) :
      CellsOnRange v.mem u.mem ((buffers b d s).pack + word n) 8 := by
    intro j hj
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    have free := g.localFree _ (g.localAt (n+j) (by change n+j < 80; omega))
    exact eq _ free.1 free.2
  have read (n : Nat) (hn : n+8 ≤ 80) : v.mem.canRead ((buffers b d s).pack + word n) 8 = true :=
    (canRead_cells_eq _ _ _ _ (span n hn)).trans (r.stable.read _ _ (caller_region_read _
      _ g.localValid (fun a ha => e.access.stackRead a (g.inLocal a ha)) n 8 hn))
  refine ⟨r.stable.thenCall g ?_,?_,?_,⟨?_,?_⟩,read 64 (by decide),read 72 (by decide)⟩
  · intro a k c
    unfold Memory.read8
    rw [eq _ k c]
  · exact (cell64 (fun i => eq _ (g.countFree i).1 (g.countFree i).2)).trans r.advanced
  · intro a ha
    have away := fun x => g.stackText a ⟨x,ha⟩
    exact (eq a (fun x => g.dstText _ ⟨x,ha⟩) (fun x => away (g.inChild a x))).trans
      (r.stable.frame a away (fun hit => g.inputText _ ⟨g.inCount _ hit,ha⟩))
  · exact (cell64 (fun i => span 64 (by decide) _ i.isLt)).trans slots.1
  · exact (cell64 (fun i => span 72 (by decide) _ i.isLt)).trans slots.2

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
    (live : t.status = .Running) (pc : t.pc = b+72)
    (stack : t.sp = (buffers b d s).pack) (preserve : kept s t)
    (slots : restoredSlots s t (buffers b d s).pack)
    (r0 : t.mem.canRead ((buffers b d s).pack+64) 8 = true)
    (r1 : t.mem.canRead ((buffers b d s).pack+72) 8 = true) :
    ∃ z, Segment b d (buffers b d s) 18 t 21 z ∧ z.mem = t.mem ∧
      z.sp = s.sp ∧ z.pc = s.readReg64 .lr ∧ z.status = .Running ∧
      z.readReg64 .x0 = t.readReg64 .x0 ∧ nonvolatile z = nonvolatile s ∧
      returnStable z = returnStable s := by
  let a := retire d 18 t
  let y := retire d 19 a
  have f := fetch_step e 18 (by decide) pc live code (by rfl)
  have aEq : a = (t.writeReg64 .sp (t.sp+64)).advancePC := effect18 d t
  have ap : a.pc = b+76 := by rw [aEq,pc_advance,pc_write_sp,pc,BitVec.add_assoc]; rfl
  have asp : a.sp = (buffers b d s).pack+64 := by rw [aEq,sp_advance,sp_write_sp,stack]
  have am : a.mem = t.mem := by rw [aEq,mem_advance,mem_write_sp]
  have al : a.status = .Running := by rw [aEq,status_advance,status_sp,live]
  have ac : TextFrame b d s a := by intro p hp; rw [am]; exact code p hp
  have ak : kept s a := by simpa [kept,aEq] using preserve
  have fa := fetch_step e 19 (by decide) ap al ac (by
    change pair false a.sp = _
    rw [asp]; rfl)
  have align : a.spAligned = true := by
    apply (sp_alignment _).mpr
    rw [asp,BitVec.toNat_add,Nat.mod_mod_of_dvd _ (show 16 ∣ 2^64 by decide)]
    have := e.valid.packAligned
    rw [show (64 : Word).toNat = 64 by rfl]
    omega
  have sp : a.sp + 16#64 = s.sp := by
    rw [asp,BitVec.add_assoc]
    exact BitVec.sub_add_cancel _ _
  have link : a.sp + 8#64 = (buffers b d s).pack + 72 := by rw [asp,BitVec.add_assoc]; rfl
  have slots0 : a.mem.read64 a.sp = s.readReg64 .x29 := by rw [am,asp]; exact slots.1
  have slots1 : a.mem.read64 (a.sp+8#64) = s.readReg64 .lr := by rw [am,link]; exact slots.2
  have yEq : y = (((a.writeReg64 .sp s.sp).writeReg64 .x29
      (s.readReg64 .x29)).writeReg64 .lr (s.readReg64 .lr)).advancePC := by
    unfold y
    rw [effect19 _ _ align (by rw [am,asp]; exact r0) (by rw [am,link]; exact r1),
      sp,slots0,slots1]
  have yp : y.pc = b+80 := by
    rw [yEq,pc_advance]
    change a.pc + _ = _
    rw [ap,BitVec.add_assoc]; rfl
  have ym : y.mem = t.mem := by rw [yEq]; exact am
  have yl : y.status = .Running := by rw [yEq]; exact al
  have yc : TextFrame b d s y := by intro p hp; rw [ym]; exact code p hp
  have fy := fetch_step e 20 (by decide) yp yl yc (by rfl)
  have ynv : nonvolatile y = nonvolatile s := by rw [yEq]; exact restoreNV _ _ _ ak
  have yr : returnStable y = returnStable s := by simpa [yEq,Reg.x29,Reg.lr] using ak.1
  refine ⟨retire d 20 y,.snoc (.snoc (.snoc .start f) fa) fy,?_,?_,?_,?_,?_,?_,?_⟩ <;> rw [effect20]
  · exact ym
  · rw [yEq]; rfl
  · exact congrFun ynv 12
  · exact yl
  · rw [yEq,aEq]; rfl
  · exact ynv
  · exact (retStable_pc _ _).trans yr


end Libp2p.RandomBlock.ARM64
