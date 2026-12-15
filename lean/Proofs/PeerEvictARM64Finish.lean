import Proofs.PeerEvictARM64Call

namespace Libp2p.PeerEvict.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient compareFlags compare_carry)
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t : State} {q : Request} {i : Nat}

open SeenFind (subrange)

open VarintLength.ARM64 (write8_allPerm write8_perm)

def released (s : State) (q : Request) (a : Word) :=
  ∃ i, selected q = some i ∧
    (Contains (peer (s.readReg64 .x2) i + 4) 4 a ∨ Contains (topicRow (s.readReg64 .x1) q i) q.row.span a)

theorem changes (s : State) (q : Request) :
    Stable (released s q) (marked s q) (expected s q) := by
  unfold expected reference
  cases hit : selected q with
  | none => exact Stable.refl _ _
  | some i =>
    let p := peer (s.readReg64 .x2) i + 4
    let m := marked s q
    let r := topicRow (s.readReg64 .x1) q i
    have start : Stable (released s q) m (m.write32 p 0) := by
      refine ⟨fun a => by simp only [Memory.write32,write8_perm],?_,
        fun a k => by simp only [Memory.canWrite,Memory.write32,write8_allPerm],?_⟩
      · intro a k ha
        unfold Memory.write32
        iterate 4 apply writeByteReadable
        exact ha
      · intro a outside
        exact IdxAdd.ARM64.write32_outside _ _ _ _ (fun j eq => outside ⟨i,hit,.inl ⟨j,eq⟩⟩)
    have clear (n j : Nat) (left : j+n = q.row.count) (cur : Memory)
        (ok : Stable (released s q) m cur) :
        Stable (released s q) m (PeerRelease.clear Memory.write64 r j cur n) := by
      induction n generalizing j cur with
      | zero => exact ok
      | succ n ih =>
        apply ih (j+1) (by omega)
        apply ok.word
        rintro a ⟨k,rfl⟩
        refine ⟨i,hit,.inr ⟨⟨j*8+k.val,by unfold PeerRelease.Request.span; omega⟩,?_⟩⟩
        simp [r,PeerRelease.cell,PeerRelease.displacement,BitVec.ofNat_add,BitVec.add_assoc]
    exact clear _ 0 (Nat.zero_add _) _ start

theorem apart (e : CallBoundary b s q) {a : Word} (h : released s q a) :
    Protected b s a ∧ ¬ localBytes s a := by
  obtain ⟨k,hk,somewhere⟩ := h
  apply e.slotApart k (selected_bound hk) a
  exact somewhere.imp (subrange 4 (by decide : 4+4 ≤ 184)) id

theorem finish (e : CallBoundary b s q) (h : Resume b s t q) :
    ∃ f, Segment b t (afterCall b s) f ∧ Preserved s f ∧ f.readReg64 .x0 = 0#64 ∧
      f.mem = expected s q ∧ f.mem.read64 (s.readReg64 .x3) = result q ∧ Footprint s f q := by
  have base := markStable s q
  have delta := changes s q
  have im : HasImage b (expected s q) := by
    apply image_transport (loaded e base)
    intro j
    exact delta.2.2.2 _ (fun ha => (apart e ha).1.1 ⟨j,rfl⟩)
  have g0 := delta.2.1 _ _ (base.2.1 _ _ (e.stack 0 (by decide)).1)
  have g1 := delta.2.1 _ _ (base.2.1 _ _ (e.stack 1 (by decide)).1)
  have d := spAlignedOf t (by rw [h.stack]; exact frameAlignment e)
  have out : (expected s q).read64 (s.readReg64 .x3) = result q := by
    refine (delta.read64 ?_).trans (readWordWrite _ _ _)
    exact fun j hj hr => (apart e hr).2 (.inr ⟨⟨j,hj⟩,rfl⟩)
  have copy (p : Word) (inside : ∀ a, Contains p 8 a → Contains (frame s) 16 a) :
      (expected s q).read64 p = (spills s).read64 p := by
    have hw := (Stable.refl (Contains (s.readReg64 .x3) 8) (spills s)).word
      (p := s.readReg64 .x3) (v := result q) (fun _ y => y)
    refine (delta.read64 ?_).trans (hw.read64 ?_)
    · exact fun j hj hr => (apart e hr).2 (.inl (inside _ ⟨⟨j,hj⟩,rfl⟩))
    · exact fun j hj => e.privateStack _ (inside _ ⟨⟨j,hj⟩,rfl⟩)
  have lr := (copy _ (fun _ => subrange 8 (by decide : 8+8 ≤ 16))).trans
    (readWordWrite (s.mem.write64 (frame s) (s.readReg64 .x29)) _ (s.readReg64 .lr))
  have fp : (expected s q).read64 (frame s) = s.readReg64 .x29 := by
    have z := (Stable.refl (Contains (frame s+8) 8) (s.mem.write64 (frame s) (s.readReg64 .x29))).word
      (p := frame s+8) (v := s.readReg64 .lr) (fun _ y => y)
    refine (copy _ (fun _ ⟨j,hj⟩ => ⟨⟨j.val,by omega⟩,hj⟩)).trans
      ((z.read64 ?_).trans (readWordWrite _ _ _))
    rintro j hj ⟨k,bad⟩
    unfold address at bad
    have wrong : BitVec.ofNat 64 j = 8#64 + BitVec.ofNat 64 k.val := by bv_omega
    have den := congrArg BitVec.toNat wrong
    simp [BitVec.toNat_add] at den
    omega
  let path : List (Fin 29) := [26,27,28]
  have sp : frame s + 16#64 = s.sp := BitVec.sub_add_cancel _ _
  simp [State.spAligned,h.stack,State.readReg64,RegFile.read] at d lr fp g0 g1
  have loc : Located b t path := by
    simp [path,Located,scalar,address,r64,allowed,State.setPC,State.writeReg64,State.readReg64,
      h.live,h.pc,h.stack,h.memory,im,State.spAligned,g0,g1,d]
  have record : trace b t path = afterCall b s := by
    simp [path,trace,afterCall,scalar,accesses,instructions,PeerRelease.ARM64.accesses,
      evalAddrMode,MemWidth.bytes,address,r64,State.setPC,State.writeReg64,State.readReg64,h.pc,h.stack]
  refine ⟨roll b t path,record ▸ loc.run,⟨?_,?_,?_⟩,?_,h.memory,?_,?_⟩
  · simp [path,roll,scalar,address,r64,State.setPC,State.writeReg64,State.readReg64,RegFile.read,
      RegFile.write,h.stack,h.memory,lr]
  · have other := h.other
    simp [ambient,h.stack] at other
    simpa [path,roll,scalar,address,r64,State.setPC,State.writeReg64,ambient,h.stack,sp] using other
  · intro j hj
    by_cases z : j = 31#5
    · subst j; rfl
    have ne : j ≠ 0#5 := by intro bad; subst j; exact (by decide : ¬ 16 ≤ (0#5).toNat) hj
    by_cases a : j = 29#5
    · subst j
      simp [path,roll,scalar,address,r64,State.setPC,State.writeReg64,State.readReg64,
        RegFile.read,RegFile.write,h.stack,h.memory,fp]
    by_cases c : j = 30#5
    · subst j
      simp [path,roll,scalar,address,r64,State.setPC,State.writeReg64,State.readReg64,
        RegFile.read,RegFile.write,h.stack,h.memory,lr]
    have prev := h.regs j hj a c z
    simp [State.readReg64,RegFile.read,z] at prev
    simp [path,roll,scalar,address,r64,State.setPC,State.writeReg64,State.readReg64,RegFile.read,
      RegFile.write,z,a,c,ne,prev]
  · rfl
  · exact h.memory.symm ▸ out
  · change Footprint s (roll b t path) q
    unfold Footprint
    change (∀ a, t.mem.perm a = _) ∧ ∀ a, _ → t.mem.cells a = _
    rw [h.memory]
    exact ⟨fun a => (delta.1 _).trans (base.1 _), fun a ha =>
      (delta.2.2.2 a (fun x => ha (.inr x))).trans (base.2.2.2 a (fun x => ha (.inl x)))⟩

end Libp2p.PeerEvict.ARM64
