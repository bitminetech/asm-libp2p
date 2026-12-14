import Proofs.PeerFindARM64Steps
import Proofs.MplexHeaderARM64

namespace Libp2p.PeerFind.ARM64
open Arm64
open ByteEquality.ARM64 (Event)
open MplexHeader (Disjoint Span subspan)
open MplexHeader.ARM64.Memory (Agree write64_canRead)
open Discv5.Baseline (Region)
set_option maxRecDepth 6000
set_option maxHeartbeats 2200000

open VarintLength.ARM64 (patchState applyStateWrites applyStateWrites_append write64_commute_patch)
open Copy.ARM64 (Peer Spares disjoint)
open ByteEquality.ARM64 (DataAccess)

theorem addr_patch (s : State) (a : Address) (b : BitVec 8) (mode : AddrMode) :
    evalAddrMode (patchState s a b) mode = evalAddrMode s mode := by cases mode <;> rfl

theorem access_patch (s : State) (a : Address) (b : BitVec 8) (i : Instr) :
    accessAt (patchState s a b) i = accessAt s i := by
  unfold accessAt
  split <;> simp only [addr_patch]

theorem patch_agree {a : Address} {access : DataAccess} (m : Memory) (b : BitVec 8)
    (away : disjoint a access) :
    Agree (m.write8 a b) m access.address access.count := by
  rintro p ⟨i,hi,rfl⟩
  simp [Memory.write8, Ne.symm (away i hi)]

theorem patch_granted (s : State) (a : Address) (b : BitVec 8) (i : Instr)
    (g : granted s i) (away : ∀ d ∈ accessAt s i, disjoint a d) :
    granted (patchState s a b) i := by
  refine ⟨?_,?_⟩
  · rw [access_patch]
    intro d member
    have same := patch_agree s.mem b (away d member)
    change (if d.write then (s.mem.write8 a b).canWrite d.address d.count
      else (s.mem.write8 a b).canRead d.address d.count) = true
    rw [same.canRead,same.canWrite]; exact g.1 d member
  · have aligned := g.2
    split at aligned <;> exact aligned

private theorem write_pair (s : State) (a : Address) (b : BitVec 8) (r q : Reg) (mode : AddrMode)
    (away : ∀ d ∈ accessAt s (.stp .W64 r q mode), disjoint a d) :
    effect (patchState s a b) (.stp .W64 r q mode) =
      patchState (effect s (.stp .W64 r q mode)) a b := by
  let p := (evalAddrMode s mode).1
  have l := away ⟨p,8,true⟩ (by simp [p,accessAt])
  have h := away ⟨p+8,8,true⟩ (by simp [p,accessAt])
  have x := write64_commute_patch s.mem p a (s.readReg64 r) b (fun i => l i.val i.isLt)
  have y := write64_commute_patch (s.mem.write64 p (s.readReg64 r)) (p + 8) a
    (s.readReg64 q) b (fun i => h i.val i.isLt)
  have reg (k : Reg) : (patchState s a b).readReg64 k = s.readReg64 k := rfl
  have mem : (patchState s a b).mem = s.mem.write8 a b := rfl
  simp only [effect,addr_patch,reg,mem]
  rw [x,y]
  cases (evalAddrMode s mode).2 with
  | none => rfl
  | some val =>
    obtain ⟨k,v⟩ := val
    cases k with
    | sp | xzr => rfl
    | gpr i => by_cases eq : i = 31#5 <;>
        simp [updated,patchState,State.setMem,State.writeReg64,eq] <;> rfl

private theorem read_pair (s : State) (a : Address) (b : BitVec 8) (r q : Reg) (mode : AddrMode)
    (away : ∀ d ∈ accessAt s (.ldp .W64 false r q mode), disjoint a d) :
    effect (patchState s a b) (.ldp .W64 false r q mode) =
      patchState (effect s (.ldp .W64 false r q mode)) a b := by
  let p := (evalAddrMode s mode).1
  have l := (patch_agree s.mem b (away ⟨p,8,false⟩ (by simp [p,accessAt]))).read64
  have h := (patch_agree s.mem b (away ⟨p+8,8,false⟩ (by simp [p,accessAt]))).read64
  have mem : (patchState s a b).mem = s.mem.write8 a b := rfl
  simp only [effect,addr_patch,mem]
  rw [l,h]
  have wr (u : State) (k : Reg) (v : Address) :
      (patchState u a b).writeReg64 k v = patchState (u.writeReg64 k v) a b := by
    cases k with
    | sp | xzr => rfl
    | gpr i => by_cases eq : i = 31#5 <;>
        simp [patchState,State.setMem,State.writeReg64,eq] <;> rfl
  have up (m : Option (Reg × Address)) : updated (patchState s a b) m =
      patchState (updated s m) a b := by cases m <;> simp [updated,wr]
  rw [up,wr,wr]; rfl

private theorem read_word (s : State) (a : Address) (b : BitVec 8) (r : Reg) (mode : AddrMode)
    (away : ∀ d ∈ accessAt s (.ldr .W64 .X64 false r mode), disjoint a d) :
    effect (patchState s a b) (.ldr .W64 .X64 false r mode) =
      patchState (effect s (.ldr .W64 .X64 false r mode)) a b := by
  let p := (evalAddrMode s mode).1
  have l := (patch_agree s.mem b (away ⟨p,8,false⟩ (by simp [p,accessAt,MemWidth.bytes]))).read64
  have mem : (patchState s a b).mem = s.mem.write8 a b := rfl
  simp only [effect,addr_patch,mem]
  rw [l]
  cases r with
  | sp | xzr => rfl
  | gpr i => by_cases eq : i = 31#5 <;>
      simp [write,patchState,State.setMem,State.writeReg64,eq] <;> rfl

private theorem read_tag (s : State) (a : Address) (b : BitVec 8)
    (away : ∀ d ∈ accessAt s (.ldr .W32 .W32 false .x9 (.Offset cursor 4)), disjoint a d) :
    effect (patchState s a b) (.ldr .W32 .W32 false .x9 (.Offset cursor 4)) =
      patchState (effect s (.ldr .W32 .W32 false .x9 (.Offset cursor 4))) a b := by
  have l := (patch_agree s.mem b (away ⟨s.readReg64 cursor + 4,4,false⟩
    (by simp [accessAt,evalAddrMode,MemWidth.bytes]))).read32
  have mem : (patchState s a b).mem = s.mem.write8 a b := rfl
  simp only [effect,mem,evalAddrMode]
  rw [show (patchState s a b).readReg64 cursor = s.readReg64 cursor from rfl,l]; rfl

private theorem store_one (s : State) (a : Address) (b : BitVec 8) (r : Reg) (mode : AddrMode)
    (away : ∀ d ∈ accessAt s (.str .X64 r mode), disjoint a d) :
    effect (patchState s a b) (.str .X64 r mode) =
      patchState (effect s (.str .X64 r mode)) a b := by
  let p := (evalAddrMode s mode).1
  have l := away ⟨p,8,true⟩ (by simp [p,accessAt,MemWidth.bytes])
  have x := write64_commute_patch s.mem p a (s.readReg64 r) b (fun i => l i.val i.isLt)
  have reg : (patchState s a b).readReg64 r = s.readReg64 r := rfl
  have mem : (patchState s a b).mem = s.mem.write8 a b := rfl
  simp only [effect,addr_patch,reg,mem]
  rw [x]; rfl

private theorem branch_patch (s : State) (a : Address) (b : BitVec 8) (d : Address) :
    effect (patchState s a b) (.b d) = patchState (effect s (.b d)) a b := by
  have pc : (patchState s a b).pc = s.pc := rfl
  simp only [effect,pc,VarintLength.ARM64.patch_setPC]

set_option linter.unusedSimpArgs false
private theorem local_0 (s : State) (a : Address) (b : BitVec 8)
    (away : ∀ d ∈ accessAt s instructions[0]!, disjoint a d) :
    effect (patchState s a b) instructions[0]! =
      patchState (effect s instructions[0]!) a b := by
  exact write_pair _ _ _ _ _ _ away

private theorem local_1 (s : State) (a : Address) (b : BitVec 8)
    (_away : ∀ d ∈ accessAt s instructions[1]!, disjoint a d) :
    effect (patchState s a b) instructions[1]! =
      patchState (effect s instructions[1]!) a b := by
  rfl

private theorem local_2 (s : State) (a : Address) (b : BitVec 8)
    (away : ∀ d ∈ accessAt s instructions[2]!, disjoint a d) :
    effect (patchState s a b) instructions[2]! =
      patchState (effect s instructions[2]!) a b := by
  exact write_pair _ _ _ _ _ _ away

private theorem local_3 (s : State) (a : Address) (b : BitVec 8)
    (away : ∀ d ∈ accessAt s instructions[3]!, disjoint a d) :
    effect (patchState s a b) instructions[3]! =
      patchState (effect s instructions[3]!) a b := by
  exact write_pair _ _ _ _ _ _ away

private theorem local_4 (s : State) (a : Address) (b : BitVec 8)
    (away : ∀ d ∈ accessAt s instructions[4]!, disjoint a d) :
    effect (patchState s a b) instructions[4]! =
      patchState (effect s instructions[4]!) a b := by
  exact write_pair _ _ _ _ _ _ away

private theorem local_5 (s : State) (a : Address) (b : BitVec 8)
    (away : ∀ d ∈ accessAt s instructions[5]!, disjoint a d) :
    effect (patchState s a b) instructions[5]! =
      patchState (effect s instructions[5]!) a b := by
  exact write_pair _ _ _ _ _ _ away

private theorem local_6 (s : State) (a : Address) (b : BitVec 8)
    (away : ∀ d ∈ accessAt s instructions[6]!, disjoint a d) :
    effect (patchState s a b) instructions[6]! =
      patchState (effect s instructions[6]!) a b := by
  exact write_pair _ _ _ _ _ _ away

private theorem local_7 (s : State) (a : Address) (b : BitVec 8)
    (_away : ∀ d ∈ accessAt s instructions[7]!, disjoint a d) :
    effect (patchState s a b) instructions[7]! =
      patchState (effect s instructions[7]!) a b := by
  rfl

private theorem local_8 (s : State) (a : Address) (b : BitVec 8)
    (_away : ∀ d ∈ accessAt s instructions[8]!, disjoint a d) :
    effect (patchState s a b) instructions[8]! =
      patchState (effect s instructions[8]!) a b := by
  rfl

private theorem local_9 (s : State) (a : Address) (b : BitVec 8)
    (away : ∀ d ∈ accessAt s instructions[9]!, disjoint a d) :
    effect (patchState s a b) instructions[9]! =
      patchState (effect s instructions[9]!) a b := by
  exact read_word _ _ _ _ _ away

private theorem local_10 (s : State) (a : Address) (b : BitVec 8)
    (_away : ∀ d ∈ accessAt s instructions[10]!, disjoint a d) :
    effect (patchState s a b) instructions[10]! =
      patchState (effect s instructions[10]!) a b := by
  rfl

private theorem local_11 (s : State) (a : Address) (b : BitVec 8)
    (away : ∀ d ∈ accessAt s instructions[11]!, disjoint a d) :
    effect (patchState s a b) instructions[11]! =
      patchState (effect s instructions[11]!) a b := by
  exact read_word _ _ _ _ _ away

private theorem local_12 (s : State) (a : Address) (b : BitVec 8)
    (_away : ∀ d ∈ accessAt s instructions[12]!, disjoint a d) :
    effect (patchState s a b) instructions[12]! =
      patchState (effect s instructions[12]!) a b := by
  rfl

private theorem local_13 (s : State) (a : Address) (b : BitVec 8)
    (away : ∀ d ∈ accessAt s instructions[13]!, disjoint a d) :
    effect (patchState s a b) instructions[13]! =
      patchState (effect s instructions[13]!) a b := by
  exact read_word _ _ _ _ _ away

private theorem local_14 (s : State) (a : Address) (b : BitVec 8)
    (_away : ∀ d ∈ accessAt s instructions[14]!, disjoint a d) :
    effect (patchState s a b) instructions[14]! =
      patchState (effect s instructions[14]!) a b := by
  have r64 (r : Reg) : (patchState s a b).readReg64 r = s.readReg64 r := rfl
  have r32 (r : Reg) : (patchState s a b).readReg32 r = s.readReg32 r := rfl
  simp [instructions,effect,r64,r32] <;> split <;> rfl

private theorem local_15 (s : State) (a : Address) (b : BitVec 8)
    (away : ∀ d ∈ accessAt s instructions[15]!, disjoint a d) :
    effect (patchState s a b) instructions[15]! =
      patchState (effect s instructions[15]!) a b := by
  exact read_tag _ _ _ away

private theorem local_16 (s : State) (a : Address) (b : BitVec 8)
    (_away : ∀ d ∈ accessAt s instructions[16]!, disjoint a d) :
    effect (patchState s a b) instructions[16]! =
      patchState (effect s instructions[16]!) a b := by
  have r64 (r : Reg) : (patchState s a b).readReg64 r = s.readReg64 r := rfl
  have r32 (r : Reg) : (patchState s a b).readReg32 r = s.readReg32 r := rfl
  simp [instructions,effect,r64,r32] <;> split <;> rfl

private theorem local_17 (s : State) (a : Address) (b : BitVec 8)
    (_away : ∀ d ∈ accessAt s instructions[17]!, disjoint a d) :
    effect (patchState s a b) instructions[17]! =
      patchState (effect s instructions[17]!) a b := by
  rfl

private theorem local_18 (s : State) (a : Address) (b : BitVec 8)
    (away : ∀ d ∈ accessAt s instructions[18]!, disjoint a d) :
    effect (patchState s a b) instructions[18]! =
      patchState (effect s instructions[18]!) a b := by
  exact read_word _ _ _ _ _ away

private theorem local_19 (s : State) (a : Address) (b : BitVec 8)
    (_away : ∀ d ∈ accessAt s instructions[19]!, disjoint a d) :
    effect (patchState s a b) instructions[19]! =
      patchState (effect s instructions[19]!) a b := by
  rfl

private theorem local_20 (s : State) (a : Address) (b : BitVec 8)
    (_away : ∀ d ∈ accessAt s instructions[20]!, disjoint a d) :
    effect (patchState s a b) instructions[20]! =
      patchState (effect s instructions[20]!) a b := by
  rfl

private theorem local_21 (s : State) (a : Address) (b : BitVec 8)
    (_away : ∀ d ∈ accessAt s instructions[21]!, disjoint a d) :
    effect (patchState s a b) instructions[21]! =
      patchState (effect s instructions[21]!) a b := by
  rfl

private theorem local_22 (s : State) (a : Address) (b : BitVec 8)
    (_away : ∀ d ∈ accessAt s instructions[22]!, disjoint a d) :
    effect (patchState s a b) instructions[22]! =
      patchState (effect s instructions[22]!) a b := by
  rfl

private theorem local_23 (s : State) (a : Address) (b : BitVec 8)
    (away : ∀ d ∈ accessAt s instructions[23]!, disjoint a d) :
    effect (patchState s a b) instructions[23]! =
      patchState (effect s instructions[23]!) a b := by
  exact store_one _ _ _ _ _ away

private theorem local_24 (s : State) (a : Address) (b : BitVec 8)
    (away : ∀ d ∈ accessAt s instructions[24]!, disjoint a d) :
    effect (patchState s a b) instructions[24]! =
      patchState (effect s instructions[24]!) a b := by
  exact store_one _ _ _ _ _ away

private theorem local_25 (s : State) (a : Address) (b : BitVec 8)
    (away : ∀ d ∈ accessAt s instructions[25]!, disjoint a d) :
    effect (patchState s a b) instructions[25]! =
      patchState (effect s instructions[25]!) a b := by
  exact write_pair _ _ _ _ _ _ away

private theorem local_26 (s : State) (a : Address) (b : BitVec 8)
    (away : ∀ d ∈ accessAt s instructions[26]!, disjoint a d) :
    effect (patchState s a b) instructions[26]! =
      patchState (effect s instructions[26]!) a b := by
  exact write_pair _ _ _ _ _ _ away

private theorem local_27 (s : State) (a : Address) (b : BitVec 8)
    (away : ∀ d ∈ accessAt s instructions[27]!, disjoint a d) :
    effect (patchState s a b) instructions[27]! =
      patchState (effect s instructions[27]!) a b := by
  exact store_one _ _ _ _ _ away

private theorem local_28 (s : State) (a : Address) (b : BitVec 8)
    (_away : ∀ d ∈ accessAt s instructions[28]!, disjoint a d) :
    effect (patchState s a b) instructions[28]! =
      patchState (effect s instructions[28]!) a b := by
  rfl

private theorem local_29 (s : State) (a : Address) (b : BitVec 8)
    (_away : ∀ d ∈ accessAt s instructions[29]!, disjoint a d) :
    effect (patchState s a b) instructions[29]! =
      patchState (effect s instructions[29]!) a b := by
  rfl

private theorem local_30 (s : State) (a : Address) (b : BitVec 8)
    (_away : ∀ d ∈ accessAt s instructions[30]!, disjoint a d) :
    effect (patchState s a b) instructions[30]! =
      patchState (effect s instructions[30]!) a b := by
  rfl

private theorem local_31 (s : State) (a : Address) (b : BitVec 8)
    (_away : ∀ d ∈ accessAt s instructions[31]!, disjoint a d) :
    effect (patchState s a b) instructions[31]! =
      patchState (effect s instructions[31]!) a b := by
  rfl

private theorem local_32 (s : State) (a : Address) (b : BitVec 8)
    (away : ∀ d ∈ accessAt s instructions[32]!, disjoint a d) :
    effect (patchState s a b) instructions[32]! =
      patchState (effect s instructions[32]!) a b := by
  exact read_word _ _ _ _ _ away

private theorem local_33 (s : State) (a : Address) (b : BitVec 8)
    (_away : ∀ d ∈ accessAt s instructions[33]!, disjoint a d) :
    effect (patchState s a b) instructions[33]! =
      patchState (effect s instructions[33]!) a b := by
  have r64 (r : Reg) : (patchState s a b).readReg64 r = s.readReg64 r := rfl
  have r32 (r : Reg) : (patchState s a b).readReg32 r = s.readReg32 r := rfl
  simp [instructions,effect,r64,r32] <;> split <;> rfl

private theorem local_34 (s : State) (a : Address) (b : BitVec 8)
    (_away : ∀ d ∈ accessAt s instructions[34]!, disjoint a d) :
    effect (patchState s a b) instructions[34]! =
      patchState (effect s instructions[34]!) a b := by
  rfl

private theorem local_35 (s : State) (a : Address) (b : BitVec 8)
    (_away : ∀ d ∈ accessAt s instructions[35]!, disjoint a d) :
    effect (patchState s a b) instructions[35]! =
      patchState (effect s instructions[35]!) a b := by
  rfl

private theorem local_36 (s : State) (a : Address) (b : BitVec 8)
    (_away : ∀ d ∈ accessAt s instructions[36]!, disjoint a d) :
    effect (patchState s a b) instructions[36]! =
      patchState (effect s instructions[36]!) a b := by
  rfl

private theorem local_37 (s : State) (a : Address) (b : BitVec 8)
    (_away : ∀ d ∈ accessAt s instructions[37]!, disjoint a d) :
    effect (patchState s a b) instructions[37]! =
      patchState (effect s instructions[37]!) a b := by
  rfl

private theorem local_38 (s : State) (a : Address) (b : BitVec 8)
    (_away : ∀ d ∈ accessAt s instructions[38]!, disjoint a d) :
    effect (patchState s a b) instructions[38]! =
      patchState (effect s instructions[38]!) a b := by
  exact branch_patch s a b (-96)

private theorem local_39 (s : State) (a : Address) (b : BitVec 8)
    (_away : ∀ d ∈ accessAt s instructions[39]!, disjoint a d) :
    effect (patchState s a b) instructions[39]! =
      patchState (effect s instructions[39]!) a b := by
  rfl

private theorem local_40 (s : State) (a : Address) (b : BitVec 8)
    (away : ∀ d ∈ accessAt s instructions[40]!, disjoint a d) :
    effect (patchState s a b) instructions[40]! =
      patchState (effect s instructions[40]!) a b := by
  exact store_one _ _ _ _ _ away

private theorem local_41 (s : State) (a : Address) (b : BitVec 8)
    (_away : ∀ d ∈ accessAt s instructions[41]!, disjoint a d) :
    effect (patchState s a b) instructions[41]! =
      patchState (effect s instructions[41]!) a b := by
  rfl

private theorem local_42 (s : State) (a : Address) (b : BitVec 8)
    (away : ∀ d ∈ accessAt s instructions[42]!, disjoint a d) :
    effect (patchState s a b) instructions[42]! =
      patchState (effect s instructions[42]!) a b := by
  exact read_pair _ _ _ _ _ _ away

private theorem local_43 (s : State) (a : Address) (b : BitVec 8)
    (away : ∀ d ∈ accessAt s instructions[43]!, disjoint a d) :
    effect (patchState s a b) instructions[43]! =
      patchState (effect s instructions[43]!) a b := by
  exact read_pair _ _ _ _ _ _ away

private theorem local_44 (s : State) (a : Address) (b : BitVec 8)
    (away : ∀ d ∈ accessAt s instructions[44]!, disjoint a d) :
    effect (patchState s a b) instructions[44]! =
      patchState (effect s instructions[44]!) a b := by
  exact read_pair _ _ _ _ _ _ away

private theorem local_45 (s : State) (a : Address) (b : BitVec 8)
    (away : ∀ d ∈ accessAt s instructions[45]!, disjoint a d) :
    effect (patchState s a b) instructions[45]! =
      patchState (effect s instructions[45]!) a b := by
  exact read_pair _ _ _ _ _ _ away

private theorem local_46 (s : State) (a : Address) (b : BitVec 8)
    (away : ∀ d ∈ accessAt s instructions[46]!, disjoint a d) :
    effect (patchState s a b) instructions[46]! =
      patchState (effect s instructions[46]!) a b := by
  exact read_pair _ _ _ _ _ _ away

private theorem local_47 (s : State) (a : Address) (b : BitVec 8)
    (away : ∀ d ∈ accessAt s instructions[47]!, disjoint a d) :
    effect (patchState s a b) instructions[47]! =
      patchState (effect s instructions[47]!) a b := by
  exact read_pair _ _ _ _ _ _ away

private theorem local_48 (s : State) (a : Address) (b : BitVec 8)
    (_away : ∀ d ∈ accessAt s instructions[48]!, disjoint a d) :
    effect (patchState s a b) instructions[48]! =
      patchState (effect s instructions[48]!) a b := by
  rfl

theorem effect_patch (s : State) (a : Address) (b : BitVec 8) (i : Fin words.length)
    (away : ∀ d ∈ accessAt s instructions[i.val]!, disjoint a d) :
    effect (patchState s a b) instructions[i.val]! =
      patchState (effect s instructions[i.val]!) a b := by
  obtain ⟨i,bound⟩ := i
  change i < 49 at bound
  have casesAt : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 := by omega
  rcases casesAt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact local_0 s a b away
  · exact local_1 s a b away
  · exact local_2 s a b away
  · exact local_3 s a b away
  · exact local_4 s a b away
  · exact local_5 s a b away
  · exact local_6 s a b away
  · exact local_7 s a b away
  · exact local_8 s a b away
  · exact local_9 s a b away
  · exact local_10 s a b away
  · exact local_11 s a b away
  · exact local_12 s a b away
  · exact local_13 s a b away
  · exact local_14 s a b away
  · exact local_15 s a b away
  · exact local_16 s a b away
  · exact local_17 s a b away
  · exact local_18 s a b away
  · exact local_19 s a b away
  · exact local_20 s a b away
  · exact local_21 s a b away
  · exact local_22 s a b away
  · exact local_23 s a b away
  · exact local_24 s a b away
  · exact local_25 s a b away
  · exact local_26 s a b away
  · exact local_27 s a b away
  · exact local_28 s a b away
  · exact local_29 s a b away
  · exact local_30 s a b away
  · exact local_31 s a b away
  · exact local_32 s a b away
  · exact local_33 s a b away
  · exact local_34 s a b away
  · exact local_35 s a b away
  · exact local_36 s a b away
  · exact local_37 s a b away
  · exact local_38 s a b away
  · exact local_39 s a b away
  · exact local_40 s a b away
  · exact local_41 s a b away
  · exact local_42 s a b away
  · exact local_43 s a b away
  · exact local_44 s a b away
  · exact local_45 s a b away
  · exact local_46 s a b away
  · exact local_47 s a b away
  · exact local_48 s a b away
#print axioms effect_patch
end Libp2p.PeerFind.ARM64
