import Proofs.PeerScoreRISCV64Placement
import Proofs.PeerScoreRISCV64Integer
noncomputable section
namespace Libp2p.PeerScore.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Discv5.Baseline
open Discv5.RISCV64.LinuxRAM
open Binary64 (File)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
variable {c : Call} {p : Mapping} {s t u : Machine} {f : File}



variable {x y : Word} {i j : Nat} {v : Machine}

def slotValue (c : Call) (p : Mapping) (t : Machine) (i : Nat) : Word :=
  loadWord p t (c.frame + word i)

structure WriteSlot (c : Call) (p : Mapping) (t u : Machine) (i : Nat) (x : Word) : Prop where
  bound : i < 176
  align : i % 8 = 0
  mem : u.mem = (storeWord p t (c.frame + word i) x).mem

theorem slotMem (e : u.mem = t.mem) (c : Call) (p : Mapping) (i : Nat) :
    slotValue c p u i = slotValue c p t i := by
  unfold slotValue loadWord Placement.view
  rw [e]

theorem WriteSlot.here (q : WriteSlot c p t u i x) (e : Boundary c p s) :
    slotValue c p u i = x := by
  rw [slotMem q.mem]
  exact MplexHeader.RISCV64.mapped_saved_word p t _ x (by intro k hk;rw [e.flat,e.flat])

theorem WriteSlot.other (q : WriteSlot c p t u i x) (e : Boundary c p s)
    (b : j < 176) (a : j % 8 = 0) (ne : j ≠ i) :
    slotValue c p u j = slotValue c p t j := by
  rw [slotMem q.mem]
  exact MplexHeader.RISCV64.mapped_outside_word _ _ _ _ _ (e.slotApart b q.bound ne a q.align)

theorem WriteSlot.same (q : WriteSlot c p t u i x) (e : Boundary c p s) (h : Same c p s t) :
    Same c p s u :=
  (h.store e (.inl (c.localAt i q.bound q.align)) x).later q.mem

theorem slotOperand (e : Boundary c p s) (i : Nat) (b : i < 176) (a : i % 8 = 0)
    (eq : slotValue c p t i = x) : Operand c p t (c.frame + word i) x :=
  ⟨.inl ⟨rfl,c.localAt i b a⟩,e.slotAligned i a,eq⟩

structure Saved (c : Call) (p : Mapping) (s t : Machine) : Prop where
  link : slotValue c p t 0 = c.caller
  x8 : some (slotValue c p t 8) = s.regs.get? .x8
  x9 : some (slotValue c p t 16) = s.regs.get? .x9
  x18 : some (slotValue c p t 24) = s.regs.get? .x18
  x19 : some (slotValue c p t 32) = s.regs.get? .x19
  x20 : some (slotValue c p t 40) = s.regs.get? .x20
  x21 : some (slotValue c p t 48) = s.regs.get? .x21
  x22 : some (slotValue c p t 56) = s.regs.get? .x22
  x23 : some (slotValue c p t 64) = s.regs.get? .x23
  x24 : some (slotValue c p t 72) = s.regs.get? .x24
  x25 : some (slotValue c p t 80) = s.regs.get? .x25
  x26 : some (slotValue c p t 88) = s.regs.get? .x26
  x27 : some (slotValue c p t 96) = s.regs.get? .x27

theorem Saved.later (k : Saved c p s t)
    (eq : ∀ j < 104, j % 8 = 0 → slotValue c p u j = slotValue c p t j) :
    Saved c p s u := by
  refine ⟨(eq 0 (by decide) (by decide)).trans k.link,
    (congrArg some (eq 8 (by decide) (by decide))).trans k.x8,
    (congrArg some (eq 16 (by decide) (by decide))).trans k.x9,
    (congrArg some (eq 24 (by decide) (by decide))).trans k.x18,
    (congrArg some (eq 32 (by decide) (by decide))).trans k.x19,
    (congrArg some (eq 40 (by decide) (by decide))).trans k.x20,
    (congrArg some (eq 48 (by decide) (by decide))).trans k.x21,
    (congrArg some (eq 56 (by decide) (by decide))).trans k.x22,
    (congrArg some (eq 64 (by decide) (by decide))).trans k.x23,
    (congrArg some (eq 72 (by decide) (by decide))).trans k.x24,
    (congrArg some (eq 80 (by decide) (by decide))).trans k.x25,
    (congrArg some (eq 88 (by decide) (by decide))).trans k.x26,
    (congrArg some (eq 96 (by decide) (by decide))).trans k.x27⟩

theorem Saved.mem (k : Saved c p s t) (eq : u.mem = t.mem) : Saved c p s u :=
  k.later (fun _ _ _ => slotMem eq _ _ _)

theorem Saved.scratch (k : Saved c p s t) (e : Boundary c p s)
    (q : WriteSlot c p t u i x) (b : 104 ≤ i) : Saved c p s u :=
  k.later (fun j hj a => q.other e (by omega) a (by omega))

structure Frame (c : Call) (p : Mapping) (s t : Machine) : Prop where
  same : Same c p s t
  saved : Saved c p s t
  sp : t.regs.get? .x2 = some c.frame

theorem Frame.mem (k : Frame c p s t) (eq : u.mem = t.mem) (sp : u.regs.get? .x2 = t.regs.get? .x2) :
    Frame c p s u := ⟨k.same.later eq,k.saved.mem eq,sp.trans k.sp⟩

theorem Frame.scratch (k : Frame c p s t) (e : Boundary c p s)
    (q : WriteSlot c p t u i x) (b : 104 ≤ i) (sp : u.regs.get? .x2 = t.regs.get? .x2) :
    Frame c p s u := ⟨q.same e k.same,k.saved.scratch e q b,sp.trans k.sp⟩

theorem Live.slotStore {a b : Fin 166} (l : Live c p s t a) (e : Boundary c p s) (f : File)
    (sp : t.regs.get? .x2 = some c.frame)
    (src : regidx) (imm : BitVec 12) (i : Nat) (bound : i < 176) (align : i % 8 = 0)
    (shape : (siteAt a).scalar = .STORE (imm,src,.Regidx 2,8))
    (effective : sign_extend (m := 64) imm = word i)
    (read : (rX_bits src).run (prepared c.base a t) = .ok x (prepared c.base a t))
    (seq : sequentialTarget 0 a = sitePC 0 b) :
    ∃ u, Segment c.base c.caller t f [event c.base a (some (c.frame + word i,8))] u f ∧
      Live c p s u b ∧ WriteSlot c p t u i x ∧
      ∀ r, integer r → u.regs.get? r = t.regs.get? r := by
  obtain ⟨edge,live⟩ := l.store e src (.Regidx 2) imm shape (.inl (c.localAt i bound align))
    (e.slotAligned _ align) (congrArg (c.frame + ·) effective)
    (ConnHandle.RISCV64.read_x2 _ _ ((prepare_read (by decide)).trans sp)) read seq
  have eventEq : observe c.base (siteAt a) t = event c.base a (some (c.frame + word i,8)) := by
    unfold observe
    rw [shape]
    change (⟨_,_,(t.regs.get? .x2).map fun v => (v + sign_extend (m := 64) imm,8)⟩ : Observation) = _
    rw [sp,effective]
    rfl
  refine ⟨_,?_,live,⟨bound,align,rfl⟩,fun r hr => store_other _ _ _ _ _ _ _ hr.1 hr.2.1⟩
  rw [← eventEq]
  exact edge f (.done _ _)

end Libp2p.PeerScore.RISCV64
