import Proofs.GSRpcRISCV64Shifts
import Proofs.QuicEmitRISCV64Words
noncomputable section
namespace Libp2p.QuicEmit.RISCV64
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


attribute [local instance] stream_handlePlacement
attribute [local instance] qresetPlacement

open SeenFind (AtByte)
variable {m n : Machine} {rs : List Record} {z : Spot}

theorem step_roomFull (e : Boundary c p s) (g : Cursor) (h : Chunk) (xs : List Chunk) :
    Progress c p s ⟨.roomFull h xs,g⟩ := by
  intro rs path ok t inv
  obtain ⟨f,agree,pc,sp,cur,ans⟩ := inv
  obtain ⟨k9,k18,k20,k21,k22,k25,ext⟩ := cur
  have l84 : Live c p s t 84 := f.live e pc
  let m84 := t
  have queue : g.queue = h::xs := ok.1
  have cond : g.room ≤ 40 := ok.2
  have exreg : t.regs.get? .x23 = some (available c.q g h) := ext
  have valid : Ready c.q g := e.valid _ _ path
  have ptr84 : m84.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m84,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg] <;> rfl
  have ok84 : c.readable (c.frame+112) 8 := ⟨rfl,.inl (.inl ⟨112,by decide,by decide,rfl⟩)⟩
  have read84 : loadWord p m84 (c.frame+112) = g.room := by
    rw [sameRead p (show m84.mem = t.mem from rfl)]
    exact ans
  let m85 := advanceRegister c.base 84 m84 .x10 (g.room)
  obtain ⟨h84,l85⟩ := l84.load (j:=85) (ptr:=c.frame) (a:=c.frame+112) (word:=g.room) e
    (.Regidx 2) (.Regidx 10) 112 .x10 id rfl ok84 (alignRead e ok84) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr84))
    read84 put10 rfl (by decide) rfl
  have r84 : Recorded c (event c.base 84 (some (c.frame+112,8))) m84 m85 := by
    apply h84.recorded
    change event c.base 84 ((m84.regs.get? .x2).map (fun y => (y + (112#64),8))) = _
    rw [ptr84]; rfl
  have ex85 := Observed.RISCV64.execute_addi (prepared c.base 85 m85) _ (.Regidx 0) (.Regidx 5) 40 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 85 m85) = .ok 0#64 _ from rfl) (put5 _ _)
  let m86 := advanceRegister c.base 85 m85 .x5 (40#64)
  obtain ⟨h85,l86⟩ := l85.writeReg (j:=86) e .x5 (40#64) rfl (by decide) rfl ex85
  have r85 : Recorded c (event c.base 85) m85 m86 := h85.recorded rfl
  have lhs86 : m86.regs.get? .x5 = some ((40#64)) := by
    simp (disch := decide) only [m86,m85,m84,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg] <;> rfl
  have rhs86 : m86.regs.get? .x10 = some ((g.room)) := by
    simp (disch := decide) only [m86,m85,m84,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg] <;> rfl
  have br86 := branch86 e l86 lhs86 rhs86
  dsimp only at br86
  have test86 : ((g.room)).toNat ≤ ((40#64)).toNat := cond
  erw [if_pos test86] at br86
  let m159 := redirect c.base 86 159 m86
  obtain ⟨h86,l159⟩ := l86.taken (j:=159) e br86
  have r86 : Recorded c (event c.base 86) m86 m159 := h86.recorded rfl
  have seg : Segment c.base c.caller t (traceAt c.base c.state c.frame c.request c.actions c.q ⟨.roomFull h xs,g⟩) m159 :=
    r84 (r85 (r86 (.done _)))
  have regs : registers c m159 (Edge.dst c.q ⟨.roomFull h xs,g⟩) := by
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,True.intro⟩
    · simp (disch := decide) only [m159,m86,m85,m84,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m159,m86,m85,m84,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m159,m86,m85,m84,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m159,m86,m85,m84,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m159,m86,m85,m84,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m159,m86,m85,m84,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg,Edge.dst,opened,bump,afterWrite] <;> rfl
  refine ⟨m159,⟨m159,seg,rfl⟩,f.same l159.stable rfl,?_,l159.pc,?_,regs,True.intro⟩
  · rw [modelMove c p s _ _ ok rfl]
    exact Delta.same (P:=c.scratch) agree rfl
  · simp (disch := decide) only [m159,m86,m85,m84,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg] <;> rfl

end Libp2p.QuicEmit.RISCV64
