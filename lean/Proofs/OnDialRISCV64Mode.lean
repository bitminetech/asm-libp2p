import Proofs.OnDialRISCV64Loop
noncomputable section
namespace Libp2p.OnDial.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



theorem copyRun (e : Boundary c p s) (nz : offset c.q ≠ 0)
    (k : Nat) (hk : k ≤ c.q.idLen) (l : Live c p s t 48)
    (h : Delta p c.rest (spills c p s) t) (mem : t.mem = u.mem)
    (x2 : t.regs.get? .x2 = some (c.frame))
    (x5 : t.regs.get? .x5 = some (c.row))
    (x10 : t.regs.get? .x10 = some (c.state))
    (x11 : t.regs.get? .x11 = some (c.request))
    (x12 : t.regs.get? .x12 = some (c.actions))
    (x13 : t.regs.get? .x13 = some (offset c.q))
    (x14 : t.regs.get? .x14 = some (word c.q.count))
    (x15 : t.regs.get? .x15 = some (c.dest))
    (x16 : t.regs.get? .x16 = some (word (room c.q)))
    (x17 : t.regs.get? .x17 = some (word k)) :
    ∃ v, SegmentAt c t (copying c k) v ∧ Live c p s v 55 ∧
      v.mem = (copyID (writeByte p) c.state c.q k u).mem ∧ v.regs.get? .x2 = some (c.frame) ∧
      v.regs.get? .x5 = some (c.row) ∧
      v.regs.get? .x10 = some (c.state) ∧
      v.regs.get? .x11 = some (c.request) ∧
      v.regs.get? .x12 = some (c.actions) ∧
      v.regs.get? .x13 = some (offset c.q) ∧
      v.regs.get? .x14 = some (word c.q.count) ∧
      v.regs.get? .x15 = some (c.dest) ∧
      v.regs.get? .x16 = some (word (room c.q)) := by
  induction k generalizing t u with
  | zero =>
    have b := branch48 e l x17
    dsimp only at b
    rw [if_pos (show word 0 = 0#64 from rfl)] at b
    obtain ⟨edge,live⟩ := l.taken (j:=55) e b
    refine ⟨_,edge.recorded rfl (.done _),live,mem,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals simp (disch := decide) only [redirected,x2,x5,x10,x11,x12,x13,x14,x15,x16]
  | succ k ih =>
    obtain ⟨m,seg,live,step,y2,y5,y10,y11,y12,y13,y14,y15,y16,y17⟩ := roundID e l h nz k hk x2 x5 x10 x11 x12 x13 x14 x15 x16 x17
    have change := (h.byte (idRest e nz k hk) (c.q.expected k)).same step
    have eq : m.mem = (writeByte p u (row c.state c.q+80+word k) (c.q.expected k)).mem := by
      rw [step,show c.row+word k+80 = row c.state c.q+80+word k by unfold Call.row; bv_omega]
      simp only [writeByte,VarintLength.RISCV64.patchByte,mem]
    obtain ⟨v,run,rest⟩ := ih (by omega) live change eq y2 y5 y10 y11 y12 y13 y14 y15 y16 y17
    exact ⟨v,Segment.append seg run,rest⟩

theorem checkMode (e : Boundary c p s) (l : Live c p s t 55)
    (h : Delta p c.rest (spills c p s) t)
    (x2 : t.regs.get? .x2 = some (c.frame))
    (x5 : t.regs.get? .x5 = some (c.row))
    (x10 : t.regs.get? .x10 = some (c.state))
    (x11 : t.regs.get? .x11 = some (c.request))
    (x12 : t.regs.get? .x12 = some (c.actions))
    (x13 : t.regs.get? .x13 = some (offset c.q))
    (x14 : t.regs.get? .x14 = some (word c.q.count))
    (x15 : t.regs.get? .x15 = some (c.dest))
    (x16 : t.regs.get? .x16 = some (word (room c.q))) :
    ∃ u, SegmentAt c t (checkPath c) u ∧ Live c p s u (if c.q.transport = 0#64 then 63 else 57) ∧
      u.mem = t.mem ∧ u.regs.get? .x2 = some (c.frame) ∧
      u.regs.get? .x5 = some (c.row) ∧
      u.regs.get? .x10 = some (c.state) ∧
      u.regs.get? .x11 = some (c.request) ∧
      u.regs.get? .x12 = some (c.actions) ∧
      u.regs.get? .x13 = some (offset c.q) ∧
      u.regs.get? .x14 = some (word c.q.count) ∧
      u.regs.get? .x15 = some (c.dest) ∧
      u.regs.get? .x16 = some (word (room c.q)) := by
  let m55 := t
  have l55 := l
  have ptr55 : m55.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m55,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x10,x11,x12,x13,x14,x15,x16,BitVec.add_zero]
  have ok55 : c.readable (c.request+112) 8 := ⟨rfl,.inr (.inr (.inl ⟨112,by decide,by decide,rfl⟩))⟩
  have read55 : loadWord p m55 (c.request+112) = c.q.transport := by
    exact (requestAt e (ownedChange e h) 112 (by decide)).trans e.inputs.transport
  let m56 := advanceRegister c.base 55 m55 .x6 (c.q.transport)
  obtain ⟨h55,l56⟩ := l55.load (j:=56) (ptr:=(c.request)) (a:=c.request+112) (word:=c.q.transport) e
    (.Regidx 11) (.Regidx 6) 112 .x6 id rfl ok55 (alignRead e ok55) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr55))
    read55 put6 rfl (by decide) rfl
  have r55 : Recorded c (event c.base 55 (some (c.request+112,8))) m55 m56 := by
    apply h55.recorded
    change event c.base 55 ((m55.regs.get? .x11).map (fun y => (y + (112#64),8))) = _
    rw [ptr55]; rfl

  have lhs : m56.regs.get? .x6 = some c.q.transport := by
    simp (disch := decide) only [m56,advance_known]
  let m57 := go c.base 56 63 m56 (c.q.transport = 0#64)
  obtain ⟨h56,l57⟩ := l56.choose (j:=63) (k:=57) e rfl (c.q.transport = 0#64) (branch56 e l56 lhs)
  have r56 : Recorded c (event c.base 56) m56 m57 := h56.recorded rfl
  refine ⟨m57,r55 (r56 (.done _)),l57,go_mem _ _ _ _ _,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m57,m56,m55,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x10,x11,x12,x13,x14,x15,x16,BitVec.add_zero]

end Libp2p.OnDial.RISCV64
