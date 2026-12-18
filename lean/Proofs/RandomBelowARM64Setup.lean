import Proofs.RandomBelowARM64Start
import Proofs.RandomBelowFrame

namespace Libp2p.RandomBelow.ARM64
open Arm64 Crypto.ARM64.Imported

variable {b : Word} {d r : Relocation} {s t : State}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2800000
variable {q : Layout} {x n : Word}

theorem effect6 (d : Relocation) (s : State)
    (aligned : s.spAligned = true) (allow : s.mem.canRead (s.sp+32#64) 8 = true) :
    retire d 6 s = (s.writeReg64 .x1 (s.mem.read64 (s.sp + 32#64))).advancePC := by
  simp [retire,instructions,execInstWithSvc,checkAddrSPAligned,evalAddrMode,
    State.readReg64,checkRegSPAligned,AddrMode.baseReg,allow,aligned,Memory.readSized,
    State.writeReg,State.readReg]

theorem effect7 (d : Relocation) (s : State)
    (aligned : s.spAligned = true) (allow : s.mem.canRead s.sp 8 = true) :
    retire d 7 s = (s.writeReg64 .x2 (s.mem.read64 s.sp)).advancePC := by
  simp [retire,instructions,execInstWithSvc,checkAddrSPAligned,evalAddrMode,
    State.readReg64,checkRegSPAligned,AddrMode.baseReg,allow,aligned,Memory.readSized,
    State.writeReg,State.readReg]

theorem effect8 (d : Relocation) (s : State)
    (allow : s.mem.canRead (s.readReg64 .x1) 8 = true) :
    retire d 8 s = (s.writeReg64 .x3 (s.mem.read64 (s.readReg64 .x1))).advancePC := by
  simp [State.readReg64] at allow
  simp [retire,instructions,execInstWithSvc,checkAddrSPAligned,evalAddrMode,
    State.readReg64,checkRegSPAligned,AddrMode.baseReg,allow,Memory.readSized,
    State.writeReg,State.readReg]

theorem effect9 (d : Relocation) (s : State) :
    retire d 9 s = (s.writeReg64 .x4 (0)).advancePC := by
  rfl

theorem effect10 (d : Relocation) (s : State) :
    retire d 10 s = (s.writeReg64 .x5 (64)).advancePC := by
  rfl

theorem setup (pc6 : t.pc = b+24) (live6 : t.status = .Running)
    (code : loaded b d t.mem) (sp : t.sp = q.pack) (aligned : t.spAligned = true)
    (slot : t.mem.read64 (q.pack+32#64) = q.slot) (block : t.mem.read64 q.pack = x)
    (bound : t.mem.read64 q.slot = n) (readSlot : t.mem.canRead (q.pack+32) 8 = true)
    (readBlock : t.mem.canRead q.pack 8 = true) (readBound : t.mem.canRead q.slot 8 = true) :
    ∃ u, Segment b d q 6 t 11 u ∧ Inv b x n u u 64 ∧ u.mem = t.mem ∧ u.sp = q.pack ∧
      u.readReg64 .x1 = q.slot ∧ u.readReg64 .x0 = t.readReg64 .x0 ∧
      nonvolatile u = nonvolatile t ∧ returnStable u = returnStable t := by
  have seg6 : Segment b d q 6 t 6 t := .start
  have mem6 : t.mem = t.mem := rfl
  have f6 : Fetched b d q 6 t := fetch_step 6 (by decide) pc6 live6 code (by
      change [DataAccess.mk false (t.sp+32) 8] = _
      rw [sp];rfl)
  let s7 := retire d 6 t
  have seg7 : Segment b d q 6 t 7 s7 := .snoc seg6 f6
  have ef6 := effect6 d t aligned (by rw [sp];exact readSlot)
  have pc7 : s7.pc = b + 28 := by simp [s7,ef6,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x0,sp,slot,block,bound,pc6,BitVec.add_assoc]
  have mem7 : s7.mem = t.mem := by simp [s7,ef6,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x0,sp,slot,block,bound]
  have live7 : s7.status = .Running := by simp [s7,ef6,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x0,sp,slot,block,bound,live6]
  have sp7 : s7.sp = q.pack := by simp [s7,ef6,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x0,sp,slot,block,bound]
  have f7 : Fetched b d q 7 s7 := fetch_step 7 (by decide) pc7 live7 (by rw [mem7];exact code) (by
      change [DataAccess.mk false (s7.sp+0#64) 8] = _
      rw [sp7,BitVec.add_zero];rfl)
  let s8 := retire d 7 s7
  have seg8 : Segment b d q 6 t 8 s8 := .snoc seg7 f7
  have ef7 := effect7 d s7 (by simpa [s7,ef6,State.spAligned] using aligned) (by rw [mem7,sp7];exact readBlock)
  have pc8 : s8.pc = b + 32 := by simp [s8,ef7,s7,ef6,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x0,sp,slot,block,bound,pc6,BitVec.add_assoc]
  have mem8 : s8.mem = t.mem := by simp [s8,ef7,s7,ef6,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x0,sp,slot,block,bound]
  have live8 : s8.status = .Running := by simp [s8,ef7,s7,ef6,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x0,sp,slot,block,bound,live6]
  have ptr8 : s8.readReg64 .x1 = q.slot := by simp [s8,ef7,s7,ef6,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x0,sp,slot,block,bound]
  have f8 : Fetched b d q 8 s8 := fetch_step 8 (by decide) pc8 live8 (by rw [mem8];exact code) (by
      change [DataAccess.mk false (s8.readReg64 .x1+0#64) 8] = _
      rw [ptr8,BitVec.add_zero];rfl)
  let s9 := retire d 8 s8
  have seg9 : Segment b d q 6 t 9 s9 := .snoc seg8 f8
  have ef8 := effect8 d s8 (by rw [mem8,ptr8];exact readBound)
  have pc9 : s9.pc = b + 36 := by simp [s9,ef8,s8,ef7,s7,ef6,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x0,sp,slot,block,bound,pc6,BitVec.add_assoc]
  have mem9 : s9.mem = t.mem := by simp [s9,ef8,s8,ef7,s7,ef6,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x0,sp,slot,block,bound]
  have live9 : s9.status = .Running := by simp [s9,ef8,s8,ef7,s7,ef6,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x0,sp,slot,block,bound,live6]
  have f9 : Fetched b d q 9 s9 := fetch_step 9 (by decide) pc9 live9 (by rw [mem9];exact code) rfl
  let s10 := retire d 9 s9
  have seg10 : Segment b d q 6 t 10 s10 := .snoc seg9 f9
  have ef9 := effect9 d s9
  have pc10 : s10.pc = b + 40 := by simp [s10,ef9,s9,ef8,s8,ef7,s7,ef6,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x0,sp,slot,block,bound,pc6,BitVec.add_assoc]
  have mem10 : s10.mem = t.mem := by simp [s10,ef9,s9,ef8,s8,ef7,s7,ef6,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x0,sp,slot,block,bound]
  have live10 : s10.status = .Running := by simp [s10,ef9,s9,ef8,s8,ef7,s7,ef6,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x0,sp,slot,block,bound,live6]
  have f10 : Fetched b d q 10 s10 := fetch_step 10 (by decide) pc10 live10 (by rw [mem10];exact code) rfl
  let s11 := retire d 10 s10
  have seg11 : Segment b d q 6 t 11 s11 := .snoc seg10 f10
  have ef10 := effect10 d s10
  have pc11 : s11.pc = b + 44 := by simp [s11,ef10,s10,ef9,s9,ef8,s8,ef7,s7,ef6,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x0,sp,slot,block,bound,pc6,BitVec.add_assoc]
  have mem11 : s11.mem = t.mem := by simp [s11,ef10,s10,ef9,s9,ef8,s8,ef7,s7,ef6,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x0,sp,slot,block,bound]
  have live11 : s11.status = .Running := by simp [s11,ef10,s10,ef9,s9,ef8,s8,ef7,s7,ef6,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x0,sp,slot,block,bound,live6]
  refine ⟨s11,seg11,?_,mem11,?_,?_,?_,?_,?_⟩
  · constructor <;> first | rfl | assumption | skip
    all_goals try simp [pending,residue_start,word,RandomBlock.word,s11,ef10,s10,ef9,s9,ef8,s8,ef7,s7,ef6,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x0,sp,slot,block,bound,pc6,live6,BitVec.add_assoc]
  all_goals try simp [s11,ef10,s10,ef9,s9,ef8,s8,ef7,s7,ef6,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x0,sp,slot,block,bound]
  all_goals funext i;interval_cases i <;> rfl

end Libp2p.RandomBelow.ARM64
