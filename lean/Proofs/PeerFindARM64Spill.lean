import Proofs.PeerFindARM64Loop

namespace Libp2p.PeerFind.ARM64
open Arm64
open ByteEquality.ARM64 (Event)
open MplexHeader (Disjoint Span subspan)
open MplexHeader.ARM64.Memory (Agree write64_canRead)
open Discv5.Baseline (Region)
set_option maxRecDepth 6000
set_option maxHeartbeats 2200000

set_option linter.unusedSimpArgs false

@[simp] theorem read_new_sp (s : State) (v : Address) (i : BitVec 5) :
    (s.writeReg64 .sp v).readReg64 (.gpr i) = s.readReg64 (.gpr i) := rfl
@[simp] theorem sp_new_sp (s : State) (v : Address) : (s.writeReg64 .sp v).sp = v := rfl
@[simp] theorem status_new_sp (s : State) (v : Address) :
    (s.writeReg64 .sp v).status = s.status := rfl
@[simp] theorem pc_new_sp (s : State) (v : Address) : (s.writeReg64 .sp v).pc = s.pc := rfl
@[simp] theorem mem_new_sp (s : State) (v : Address) : (s.writeReg64 .sp v).mem = s.mem := rfl

def spillSites : List (Fin words.length) :=
  [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩]

theorem instruction_0 : instructions[0]! = .stp .W64 .x29 .lr (.PreIndex .sp (-160)) := rfl
theorem instruction_1 : instructions[1]! = .addSubImm .W64 .ADD .x29 .sp 0 false := rfl
theorem instruction_2 : instructions[2]! = .stp .W64 query queryLength (.Offset .sp 16) := rfl
theorem instruction_3 : instructions[3]! = .stp .W64 cursor remaining (.Offset .sp 32) := rfl
theorem instruction_4 : instructions[4]! = .stp .W64 savedOutput state (.Offset .sp 48) := rfl
theorem instruction_5 : instructions[5]! = .stp .W64 (.gpr 25) (.gpr 26) (.Offset .sp 64) := rfl
theorem instruction_6 : instructions[6]! = .stp .W64 (.gpr 27) (.gpr 28) (.Offset .sp 80) := rfl

def spillEvents (base sp : Address) : List Event :=
  [(site base 0, [⟨sp,8,true⟩, ⟨sp + 8,8,true⟩]),
   (site base 1, []),
   (site base 2, [⟨sp + 16,8,true⟩, ⟨sp + 24,8,true⟩]),
   (site base 3, [⟨sp + 32,8,true⟩, ⟨sp + 40,8,true⟩]),
   (site base 4, [⟨sp + 48,8,true⟩, ⟨sp + 56,8,true⟩]),
   (site base 5, [⟨sp + 64,8,true⟩, ⟨sp + 72,8,true⟩]),
   (site base 6, [⟨sp + 80,8,true⟩, ⟨sp + 88,8,true⟩])]

def savedMemory (s : State) (sp : Address) : Memory :=
  let m := s.mem.write64 (sp + 0#64) (s.readReg64 (.gpr 29))
  let m := m.write64 (sp + 8#64) (s.readReg64 (.gpr 30))
  let m := m.write64 (sp + 16#64) (s.readReg64 (.gpr 19))
  let m := m.write64 (sp + 24#64) (s.readReg64 (.gpr 20))
  let m := m.write64 (sp + 32#64) (s.readReg64 (.gpr 21))
  let m := m.write64 (sp + 40#64) (s.readReg64 (.gpr 22))
  let m := m.write64 (sp + 48#64) (s.readReg64 (.gpr 23))
  let m := m.write64 (sp + 56#64) (s.readReg64 (.gpr 24))
  let m := m.write64 (sp + 64#64) (s.readReg64 (.gpr 25))
  let m := m.write64 (sp + 72#64) (s.readReg64 (.gpr 26))
  let m := m.write64 (sp + 80#64) (s.readReg64 (.gpr 27))
  m.write64 (sp + 88#64) (s.readReg64 (.gpr 28))

theorem spill {base sp : Address} (s : State) (pc : s.pc = site base 0)
    (live : s.status = .Running) (align : s.spAligned = true)
    (addr : s.sp + 0xffffffffffffff60#64 = sp)
    (st : StackGrant sp s.mem) (c : CodeGrant base sp s.mem) :
    let t := segment s spillSites
    SegmentReady base s spillSites ∧ eventsAt s spillSites = spillEvents base sp ∧
    t.pc = site base 7 ∧ t.status = s.status ∧ t.mem = savedMemory s sp ∧ t.sp = sp ∧
    t.readReg64 .x0 = s.readReg64 .x0 ∧ t.readReg64 .x1 = s.readReg64 .x1 ∧
    t.readReg64 inputLength = s.readReg64 inputLength ∧
    t.readReg64 output = s.readReg64 output := by
  have align0 : (s.sp &&& 15#64 == 0#64) = true := align
  have align1 : (sp &&& 15#64 == 0#64) = true := by
    exact (MplexHeader.ARM64.sp_alignment (s.writeReg64 .sp sp)).mpr st.aligned
  have image := c.self
  have disj (i : Nat) (bound : i + 8 ≤ 152) :
      Disjoint base 196 (sp + BitVec.ofNat 64 i) 8 :=
    fun a h k => upper_away c.wrapperAway a h (subspan bound k)
  have w0 := st.writes 0 (by decide)
  have d0 := disj 0 (by decide)
  have w8 := st.writes 8 (by decide)
  have d8 := disj 8 (by decide)
  have w16 := st.writes 16 (by decide)
  have d16 := disj 16 (by decide)
  have w24 := st.writes 24 (by decide)
  have d24 := disj 24 (by decide)
  have w32 := st.writes 32 (by decide)
  have d32 := disj 32 (by decide)
  have w40 := st.writes 40 (by decide)
  have d40 := disj 40 (by decide)
  have w48 := st.writes 48 (by decide)
  have d48 := disj 48 (by decide)
  have w56 := st.writes 56 (by decide)
  have d56 := disj 56 (by decide)
  have w64 := st.writes 64 (by decide)
  have d64 := disj 64 (by decide)
  have w72 := st.writes 72 (by decide)
  have d72 := disj 72 (by decide)
  have w80 := st.writes 80 (by decide)
  have d80 := disj 80 (by decide)
  have w88 := st.writes 88 (by decide)
  have d88 := disj 88 (by decide)
  simp only [BitVec.add_zero] at w0 d0
  simp only [spillSites,SegmentReady,eventsAt,segment,Fin.val_mk,
    instruction_0,instruction_1,instruction_2,instruction_3,instruction_4,instruction_5,instruction_6]
  simp [effect,write,updated,evalAddrMode,accessAt,granted,AddrMode.baseReg,site,spillEvents,
    savedMemory,Reg.x29,Reg.lr,Reg.x0,Reg.x1,cursor,remaining,state,query,queryLength,
    inputLength,output,savedOutput,addr,BitVec.add_assoc,c.self,live,pc,State.spAligned,
    align0,align1,canWrite_word,w0,w8,w16,w24,w32,w40,w48,w56,w64,w72,w80,w88]
  all_goals repeat' first | apply And.intro | apply image_write | assumption

#print axioms spill
end Libp2p.PeerFind.ARM64
