import Requirements.KeepOutboundX86_64Equal
import Proofs.KeepOutboundX86_64LeafPatch

namespace Libp2p.KeepOutbound.X86_64
open X86
open Reference.KeepOutbound
open ListOutbound.X86_64 (Span)
open VarintLength.X86_64 (ambient)
set_option maxHeartbeats 2300000
set_option maxRecDepth 10000

open VarintLength.X86_64 (RelatedPatch ReadEq may_readN writeN_commute)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 10000000

variable {s : Cpu} {m : Mem} {a : Val} {b : BitVec 8}

theorem read_peer (memory : ReadEq m (s.mem.write a b)) (size : Size) (p : Val)
    (apart : ¬ Span p size.bytes a) :
    m.readSize size p = s.mem.readSize size p := by
  apply may_readN
  intro i hi
  rw [memory, Mem.read_write_ne _ _ _ _ (fun eq => apart ⟨i, hi, eq.symm⟩)]

def Preserves (inst : Instr) : Prop :=
  ∀ (s : Cpu) (m : Mem) (a : Val) (b : BitVec 8), s.ms = none →
    ReadEq m (s.mem.write a b) → PeerSafe (observe s inst) a →
    RelatedPatch (step inst s) (step inst {s with mem := m}) a b

local macro "patch_op" : tactic =>
  `(tactic|
    (intro s m a b live memory safe
     simp [observe, YamuxHeader.X86_64.operandAccess,PeerSafe] at safe
     simp [step,Cpu.stopped,Op.lockIllegal,live,wellFormed2,Operand.isMem,
       Cpu.readOperand,Cpu.readMem,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setRip,Cpu.setFlags,
       Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.halt,Cpu.undefBit,Cpu.writeMem]
     try rw [read_peer memory _ _ (by exact safe)]
     try rw [read_peer memory _ _ (by exact safe.1)]
     repeat split
     all_goals first
       | exact ⟨rfl,memory⟩
       | exact ⟨rfl,writeN_commute memory _ _ _ (fun i hi eq => safe ⟨i,hi,eq⟩)⟩
       | exact ⟨rfl,writeN_commute memory _ _ _ (fun i hi eq => safe.2 ⟨i,hi,eq⟩)⟩))

theorem patch_push (r : GPR) (len : Nat) : Preserves ⟨.push .q (.reg r),len⟩ := by patch_op

theorem patch_pop (r : GPR) (len : Nat) : Preserves ⟨.pop .q (.reg r),len⟩ := by patch_op

theorem patch_loadQ (r : GPR) (ea : Ea) (len : Nat) : Preserves ⟨.mov .q (.reg r) (.mem ea),len⟩ := by patch_op

theorem patch_loadD (r : GPR) (ea : Ea) (len : Nat) : Preserves ⟨.mov .d (.reg r) (.mem ea),len⟩ := by patch_op

theorem patch_storeQ (r : GPR) (ea : Ea) (len : Nat) : Preserves ⟨.mov .q (.mem ea) (.reg r),len⟩ := by patch_op

theorem patch_storeD (r : GPR) (ea : Ea) (len : Nat) : Preserves ⟨.mov .d (.mem ea) (.reg r),len⟩ := by patch_op

theorem patch_zero (ea : Ea) (len : Nat) : Preserves ⟨.mov .q (.mem ea) (.imm 0),len⟩ := by patch_op

theorem patch_incM (ea : Ea) (len : Nat) : Preserves ⟨.un .inc .q (.mem ea),len⟩ := by patch_op

theorem patch_cmpM (r : GPR) (ea : Ea) (len : Nat) : Preserves ⟨.bin .cmp .q (.reg r) (.mem ea),len⟩ := by patch_op

theorem patch_call (d : Val) (len : Nat) : Preserves ⟨.call (.rel d),len⟩ := by patch_op

theorem patch_ret  (len : Nat) : Preserves ⟨.ret,len⟩ := by patch_op

theorem patch_lea (r : GPR) (ea : Ea) (len : Nat) : Preserves ⟨.lea .q r ea,len⟩ := by patch_op

theorem patch_jump (d : Val) (len : Nat) : Preserves ⟨.jmp (.rel d),len⟩ := by patch_op

theorem patch_jcc (cc : Cc) (d : Val) (len : Nat) : Preserves ⟨.jcc cc d,len⟩ := by patch_op

theorem patch_cmov (r p : GPR) (len : Nat) : Preserves ⟨.cmov .ae .q r (.reg p),len⟩ := by patch_op

theorem patch_move (r p : GPR) (len : Nat) : Preserves ⟨.mov .q (.reg r) (.reg p),len⟩ := by patch_op

theorem patch_addI (r : GPR) (v : Val) (len : Nat) : Preserves ⟨.bin .add .q (.reg r) (.imm v),len⟩ := by patch_op

theorem patch_subI (r : GPR) (v : Val) (len : Nat) : Preserves ⟨.bin .sub .q (.reg r) (.imm v),len⟩ := by patch_op

theorem patch_inc (r : GPR) (len : Nat) : Preserves ⟨.un .inc .q (.reg r),len⟩ := by patch_op

theorem patch_dec (r : GPR) (len : Nat) : Preserves ⟨.un .dec .q (.reg r),len⟩ := by patch_op

theorem patch_add (r p : GPR) (len : Nat) : Preserves ⟨.bin .add .q (.reg r) (.reg p),len⟩ := by patch_op

theorem patch_test (r p : GPR) (len : Nat) : Preserves ⟨.bin .test .q (.reg r) (.reg p),len⟩ := by patch_op

theorem patch_xor (r p : GPR) (len : Nat) : Preserves ⟨.bin .xor .d (.reg r) (.reg p),len⟩ := by patch_op

theorem patch_cmp (r p : GPR) (len : Nat) : Preserves ⟨.bin .cmp .q (.reg r) (.reg p),len⟩ := by patch_op

end Libp2p.KeepOutbound.X86_64
