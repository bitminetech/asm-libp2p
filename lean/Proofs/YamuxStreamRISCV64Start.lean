import Proofs.YamuxStreamRISCV64Branch
import Proofs.YamuxStreamRISCV64Changes
noncomputable section
namespace Libp2p.YamuxStream.RISCV64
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


open SeenFind (AtByte)

theorem execute_xor (s after : Machine) (rs2 rs1 dst : regidx) (x y : BitVec 64)
    (first : (rX_bits rs1).run s = .ok x s) (second : (rX_bits rs2).run s = .ok y s)
    (write : (wX_bits dst (x ^^^ y)).run s = .ok () after) :
    (execute_RTYPE rs2 rs1 dst .XOR).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_RTYPE, run_bind, run_pure, first, second, write, RETIRE_SUCCESS]

def middle (c : Call) : List Observation :=
  [event c.base 5 (some (c.request,8)),
   event c.base 6,
   event c.base 7 (some (c.frame+64,8)),
   event c.base 8 (some (c.state+conn c.q+1520,8)),
   event c.base 9 (some (c.frame+40,8)),
   event c.base 10 (some (c.request+8,8)),
   event c.base 11 (some (c.frame+48,8)),
   event c.base 12 (some (c.request+16,8)),
   event c.base 13 (some (c.frame+56,8)),
   event c.base 14,
   event c.base 15]

theorem middleRun (e : Boundary c p s) (l5 : Live c p s t 5)
    (mem : t.mem = (spills c p s).mem) (sp : t.regs.get? .x2 = some c.frame)
    (state : t.regs.get? .x10 = some c.state) (req : t.regs.get? .x11 = some c.request) (out : t.regs.get? .x12 = some c.actions) :
    ∃ u, Segment c.base c.caller t (middle c) u ∧ Stable p s u ∧
      Args c u (c.base-848) (c.base+64) c.state (c.frame+40) c.actions ∧ u.mem = (preparedQuery c p s).mem := by
  let m5 := t
  have delta5 : Delta p c.localMem.Contains s m5 := (spillChange e).same mem
  have rd : loadWord p m5 c.request = conn c.q := by
    have own : Delta p c.owned s m5 := by
      intro a away
      exact delta5 a (fun x d => away x (.inl d))
    have b := requestAt e own 0 (by decide)
    rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at b
    exact b.trans e.inputs.connection
  have ptr5 : m5.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m5,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,state,req,sp,out,BitVec.add_zero]
  have ok5 : c.readable (c.request) 8 := ⟨rfl,.inr (.inl rfl)⟩
  have read5 : loadWord p m5 (c.request) = conn c.q := by
    exact rd
  let m6 := advanceRegister c.base 5 m5 .x13 (conn c.q)
  obtain ⟨h5,l6⟩ := l5.load (j:=6) (ptr:=c.request) (a:=c.request) (word:=conn c.q) e
    (.Regidx 11) (.Regidx 13) 0 .x13 id rfl ok5 (alignRead e ok5) (BitVec.add_zero _)
    (reg11 _ _ ((prepare_read (by decide)).trans ptr5))
    read5 put13 rfl (by decide) rfl
  have r5 : Recorded c (event c.base 5 (some (c.request,8))) m5 m6 := by
    apply h5.recorded
    change event c.base 5 ((m5.regs.get? .x11).map (fun y => (y + (0#64),8))) = _
    rw [ptr5]; simp
  have lhs6 : m6.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m6,m5,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,state,req,sp,out,BitVec.add_zero]
  have rhs6 : m6.regs.get? .x13 = some (conn c.q) := by
    simp (disch := decide) only [m6,m5,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,state,req,sp,out,BitVec.add_zero]
  have ex6 := Observed.RISCV64.execute_add (prepared c.base 6 m6) _ (.Regidx 13) (.Regidx 10) (.Regidx 13) _ _
    (reg10 _ _ ((prepare_read (by decide)).trans lhs6)) (reg13 _ _ ((prepare_read (by decide)).trans rhs6)) (put13 _ _)
  let m7 := advanceRegister c.base 6 m6 .x13 (c.state + conn c.q)
  obtain ⟨h6,l7⟩ := l6.writeReg (j:=7) e .x13 (c.state + conn c.q) rfl (by decide) rfl ex6
  have r6 : Recorded c (event c.base 6) m6 m7 := h6.recorded rfl
  have ptr7 : m7.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m7,m6,m5,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,state,req,sp,out,BitVec.add_zero]
  have val7 : m7.regs.get? .x13 = some (c.state+conn c.q) := by
    simp (disch := decide) only [m7,m6,m5,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,state,req,sp,out,BitVec.add_zero]
  let m8 := storeAdvanced p c.base 7 m7 (c.frame+64) (c.state+conn c.q)
  obtain ⟨h7,l8⟩ := l7.store (j:=8) (word:=c.state+conn c.q) (ptr:=c.frame) (a:=c.frame+64) e
    (.Regidx 13) (.Regidx 2) 64 rfl (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) : c.writable (c.frame+64)) (alignWrite e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) : c.writable (c.frame+64))) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr7))
    (reg13 _ _ ((prepare_read (by decide)).trans val7)) rfl
  have r7 : Recorded c (event c.base 7 (some (c.frame+64,8))) m7 m8 := by
    apply h7.recorded
    change event c.base 7 ((m7.regs.get? .x2).map (fun y => (y + (64#64),8))) = _
    rw [ptr7]; rfl

  have d8 : Delta p c.localMem.Contains s m8 :=
    Delta.word e delta5 (ok64 c) (stackWord e (show c.localWord (c.frame+64) from .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) _
  have rg := StreamNew.ownerRange e.valid.stream
  have location : c.state+word ((conn c.q).toNat+1520) = c.state+conn c.q+1520 := by
    simp [word,BitVec.ofNat_add,BitVec.add_assoc]
  have span : (conn c.q).toNat+1520+8 ≤ c.q.stream.streams.offset := by unfold conn; omega
  have header := readFixed e _ span d8
  rw [location] at header
  have ptr8 : m8.regs.get? .x13 = some (c.state+conn c.q) := by
    simp (disch := decide) only [m8,m7,m6,m5,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,state,req,sp,out,BitVec.add_zero]
  have ok8 : c.readable (c.state+conn c.q+1520) 8 := ⟨rfl,.inl (connW e 1520 (by decide) (by decide))⟩
  have read8 : loadWord p m8 (c.state+conn c.q+1520) = c.q.stream.head := by
    exact header.trans e.inputs.head
  let m9 := advanceRegister c.base 8 m8 .x14 (c.q.stream.head)
  obtain ⟨h8,l9⟩ := l8.load (j:=9) (ptr:=c.state+conn c.q) (a:=c.state+conn c.q+1520) (word:=c.q.stream.head) e
    (.Regidx 13) (.Regidx 14) 1520 .x14 id rfl ok8 (alignRead e ok8) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans ptr8))
    read8 put14 rfl (by decide) rfl
  have r8 : Recorded c (event c.base 8 (some (c.state+conn c.q+1520,8))) m8 m9 := by
    apply h8.recorded
    change event c.base 8 ((m8.regs.get? .x13).map (fun y => (y + (1520#64),8))) = _
    rw [ptr8]; rfl
  have ptr9 : m9.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m9,m8,m7,m6,m5,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,state,req,sp,out,BitVec.add_zero]
  have val9 : m9.regs.get? .x14 = some (c.q.stream.head) := by
    simp (disch := decide) only [m9,m8,m7,m6,m5,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,state,req,sp,out,BitVec.add_zero]
  let m10 := storeAdvanced p c.base 9 m9 (c.frame+40) (c.q.stream.head)
  obtain ⟨h9,l10⟩ := l9.store (j:=10) (word:=c.q.stream.head) (ptr:=c.frame) (a:=c.frame+40) e
    (.Regidx 14) (.Regidx 2) 40 rfl (.inl (.inr (.inr (.inr (.inr (.inl rfl))))) : c.writable (c.frame+40)) (alignWrite e (.inl (.inr (.inr (.inr (.inr (.inl rfl))))) : c.writable (c.frame+40))) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr9))
    (reg14 _ _ ((prepare_read (by decide)).trans val9)) rfl
  have r9 : Recorded c (event c.base 9 (some (c.frame+40,8))) m9 m10 := by
    apply h9.recorded
    change event c.base 9 ((m9.regs.get? .x2).map (fun y => (y + (40#64),8))) = _
    rw [ptr9]; rfl
  have d10 : Delta p c.localMem.Contains s m10 :=
    Delta.word e d8 (ok40 c) (stackWord e (show c.localWord (c.frame+40) from .inr (.inr (.inr (.inr (.inl rfl)))))) _
  have ptr10 : m10.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m10,m9,m8,m7,m6,m5,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,state,req,sp,out,BitVec.add_zero]
  have ok10 : c.readable (c.request+8) 8 := ⟨rfl,.inr (.inr (.inl rfl))⟩
  have read10 : loadWord p m10 (c.request+8) = c.q.stream.wire := by
    exact (requestAt e (d10.widen (fun _ g => .inl g)) 8 (by decide)).trans e.inputs.id
  let m11 := advanceRegister c.base 10 m10 .x14 (c.q.stream.wire)
  obtain ⟨h10,l11⟩ := l10.load (j:=11) (ptr:=c.request) (a:=c.request+8) (word:=c.q.stream.wire) e
    (.Regidx 11) (.Regidx 14) 8 .x14 id rfl ok10 (alignRead e ok10) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr10))
    read10 put14 rfl (by decide) rfl
  have r10 : Recorded c (event c.base 10 (some (c.request+8,8))) m10 m11 := by
    apply h10.recorded
    change event c.base 10 ((m10.regs.get? .x11).map (fun y => (y + (8#64),8))) = _
    rw [ptr10]; rfl
  have ptr11 : m11.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m11,m10,m9,m8,m7,m6,m5,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,state,req,sp,out,BitVec.add_zero]
  have val11 : m11.regs.get? .x14 = some (c.q.stream.wire) := by
    simp (disch := decide) only [m11,m10,m9,m8,m7,m6,m5,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,state,req,sp,out,BitVec.add_zero]
  let m12 := storeAdvanced p c.base 11 m11 (c.frame+48) (c.q.stream.wire)
  obtain ⟨h11,l12⟩ := l11.store (j:=12) (word:=c.q.stream.wire) (ptr:=c.frame) (a:=c.frame+48) e
    (.Regidx 14) (.Regidx 2) 48 rfl (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) : c.writable (c.frame+48)) (alignWrite e (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) : c.writable (c.frame+48))) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr11))
    (reg14 _ _ ((prepare_read (by decide)).trans val11)) rfl
  have r11 : Recorded c (event c.base 11 (some (c.frame+48,8))) m11 m12 := by
    apply h11.recorded
    change event c.base 11 ((m11.regs.get? .x2).map (fun y => (y + (48#64),8))) = _
    rw [ptr11]; rfl
  have d12 : Delta p c.localMem.Contains s m12 :=
    Delta.word e d10 (ok48 c) (stackWord e (show c.localWord (c.frame+48) from .inr (.inr (.inr (.inr (.inr (.inl rfl))))))) _
  have ptr12 : m12.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m12,m11,m10,m9,m8,m7,m6,m5,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,state,req,sp,out,BitVec.add_zero]
  have ok12 : c.readable (c.request+16) 8 := ⟨rfl,.inr (.inr (.inr (rfl)))⟩
  have read12 : loadWord p m12 (c.request+16) = c.q.side := by
    exact (requestAt e (d12.widen (fun _ g => .inl g)) 16 (by decide)).trans e.inputs.side
  let m13 := advanceRegister c.base 12 m12 .x14 (c.q.side)
  obtain ⟨h12,l13⟩ := l12.load (j:=13) (ptr:=c.request) (a:=c.request+16) (word:=c.q.side) e
    (.Regidx 11) (.Regidx 14) 16 .x14 id rfl ok12 (alignRead e ok12) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr12))
    read12 put14 rfl (by decide) rfl
  have r12 : Recorded c (event c.base 12 (some (c.request+16,8))) m12 m13 := by
    apply h12.recorded
    change event c.base 12 ((m12.regs.get? .x11).map (fun y => (y + (16#64),8))) = _
    rw [ptr12]; rfl
  have ptr13 : m13.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m13,m12,m11,m10,m9,m8,m7,m6,m5,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,state,req,sp,out,BitVec.add_zero]
  have val13 : m13.regs.get? .x14 = some (c.q.side) := by
    simp (disch := decide) only [m13,m12,m11,m10,m9,m8,m7,m6,m5,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,state,req,sp,out,BitVec.add_zero]
  let m14 := storeAdvanced p c.base 13 m13 (c.frame+56) (c.q.side)
  obtain ⟨h13,l14⟩ := l13.store (j:=14) (word:=c.q.side) (ptr:=c.frame) (a:=c.frame+56) e
    (.Regidx 14) (.Regidx 2) 56 rfl (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) : c.writable (c.frame+56)) (alignWrite e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) : c.writable (c.frame+56))) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr13))
    (reg14 _ _ ((prepare_read (by decide)).trans val13)) rfl
  have r13 : Recorded c (event c.base 13 (some (c.frame+56,8))) m13 m14 := by
    apply h13.recorded
    change event c.base 13 ((m13.regs.get? .x2).map (fun y => (y + (56#64),8))) = _
    rw [ptr13]; rfl
  have src14 : m14.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,state,req,sp,out,BitVec.add_zero]
  have ex14 := Observed.RISCV64.execute_addi (prepared c.base 14 m14) _ (.Regidx 2) (.Regidx 11) 40 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src14)) (put11 _ _)
  let m15 := advanceRegister c.base 14 m14 .x11 (c.frame+40)
  obtain ⟨h14,l15⟩ := l14.writeReg (j:=15) e .x11 (c.frame+40) rfl (by decide) rfl ex14
  have r14 : Recorded c (event c.base 14) m14 m15 := h14.recorded rfl
  let m16 := enterFirst c.base m15
  obtain ⟨h15,stable⟩ := transferFirst e l15
  have r15 : Recorded c (event c.base 15) m15 m16 := h15.recorded rfl
  have atCall : Args c m16 (c.base-848) (c.base+64) c.state (c.frame+40) c.actions := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_,?_⟩
    · unfold m16; rw [enterFirst,read_put_other _ _ _ _ (by decide),read_put,linkFirst]
    all_goals simp (disch := decide) only [m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,state,req,sp,out,BitVec.add_zero]
  refine ⟨m16,r5 (r6 (r7 (r8 (r9 (r10 (r11 (r12 (r13 (r14 (r15 (.done _))))))))))),stable,atCall,?_⟩
  exact storeEq (storeEq (storeEq (storeEq mem (c.frame+64) (c.state+conn c.q) p)
    (c.frame+40) c.q.stream.head p) (c.frame+48) c.q.stream.wire p) (c.frame+56) c.q.side p

theorem start (e : Boundary c p s) :
    ∃ u, Segment c.base c.caller s (firstPath c) u ∧ Stable p s u ∧
      Args c u (c.base-848) (c.base+64) c.state (c.frame+40) c.actions ∧
      u.mem = (preparedQuery c p s).mem := by
  obtain ⟨t,a,l,m,sp,x,r,y⟩ := prefixRun e
  obtain ⟨u,z,rest⟩ := middleRun e l m sp x r y
  exact ⟨u,Segment.append a z,rest⟩


end Libp2p.YamuxStream.RISCV64
