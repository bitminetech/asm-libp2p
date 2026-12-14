import Proofs.PeerFindARM64Spill

namespace Libp2p.PeerFind.ARM64
open Arm64
open ByteEquality.ARM64 (Event)
open MplexHeader (Disjoint Span subspan)
open MplexHeader.ARM64.Memory (Agree write64_canRead)
open Discv5.Baseline (Region)
set_option maxRecDepth 6000
set_option maxHeartbeats 2200000

set_option linter.unusedSimpArgs false

def loadSites : List (Fin words.length) :=
  [⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩]

theorem instruction_7 : instructions[7]! = .logicalShift .W64 .ORR state .xzr .x0 .LSL 0 := rfl
theorem instruction_8 : instructions[8]! = .logicalShift .W64 .ORR query .xzr .x1 .LSL 0 := rfl
theorem instruction_9 : instructions[9]! = .ldr .W64 .X64 false queryLength (.Offset inputLength 0) := rfl
theorem instruction_10 : instructions[10]! = .logicalShift .W64 .ORR savedOutput .xzr output .LSL 0 := rfl
theorem instruction_11 : instructions[11]! = .ldr .W64 .X64 false cursor (.Offset state 1328) := rfl
theorem instruction_12 : instructions[12]! = .addSubShift .W64 .ADD cursor state cursor .LSL 0 := rfl
theorem instruction_13 : instructions[13]! = .ldr .W64 .X64 false remaining (.Offset state 1336) := rfl

def loadEvents (base node len : Address) : List Event :=
  [(site base 7, []), (site base 8, []), (site base 9, [⟨len,8,false⟩]),
   (site base 10, []), (site base 11, [⟨node + 1328,8,false⟩]), (site base 12, []),
   (site base 13, [⟨node + 1336,8,false⟩])]

theorem load_header {base : Address} (s : State) (pc : s.pc = site base 7)
    (live : s.status = .Running) (image : HasImage base s.mem)
    (len : s.mem.canRead (s.readReg64 inputLength) 8 = true)
    (tab : s.mem.canRead (s.readReg64 .x0 + 1328#64) 8 = true)
    (cnt : s.mem.canRead (s.readReg64 .x0 + 1336#64) 8 = true) :
    let t := segment s loadSites
    SegmentReady base s loadSites ∧
    eventsAt s loadSites = loadEvents base (s.readReg64 .x0) (s.readReg64 inputLength) ∧
    t.pc = site base 14 ∧ t.status = s.status ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
    t.readReg64 state = s.readReg64 .x0 ∧ t.readReg64 query = s.readReg64 .x1 ∧
    t.readReg64 queryLength = s.mem.read64 (s.readReg64 inputLength) ∧
    t.readReg64 savedOutput = s.readReg64 output ∧
    t.readReg64 cursor = s.readReg64 .x0 + s.mem.read64 (s.readReg64 .x0 + 1328#64) ∧
    t.readReg64 remaining = s.mem.read64 (s.readReg64 .x0 + 1336#64) := by
  simp only [inputLength,Reg.x0] at len tab cnt
  simp only [loadSites,SegmentReady,eventsAt,segment,Fin.val_mk,
    instruction_7,instruction_8,instruction_9,instruction_10,instruction_11,
    instruction_12,instruction_13]
  simp [effect,write,updated,evalAddrMode,accessAt,granted,AddrMode.baseReg,site,loadEvents,
    Reg.x0,Reg.x1,Reg.xzr,cursor,remaining,state,query,queryLength,inputLength,output,
    savedOutput,BitVec.add_assoc,image,live,pc,len,tab,cnt] <;> assumption

#print axioms load_header
end Libp2p.PeerFind.ARM64
