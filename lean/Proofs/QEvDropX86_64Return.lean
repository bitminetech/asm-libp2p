import Proofs.QEvDropX86_64Reference
import Requirements.QEvDropX86_64Equal

namespace Libp2p.QEvDrop.X86_64

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree)
open Copy.X86_64 (byteView)
open VarintPut.X86_64 (Observation)
open VarintLength.X86_64 (ambient)

set_option maxRecDepth 30000
set_option maxHeartbeats 1800000

variable {base : Val} {s t u : Cpu} {records : Events} {accepted : Nat}

theorem readOutside (e : Entry base s records accepted) (r : referenceMatch s t records accepted)
    {a : Val} (noStack : ¬Span (frame s) 80 a)
    (noState : ¬Span (stateAddress s) (partOffset + capacity) a) : t.mem.read a = s.mem.read a := by
  have apart : ¬Copy.Within (stateAddress s).toNat (partOffset + capacity) a.toNat :=
    fun hit => noState (withinState hit)
  have bound := (retained_wellFormed records accepted e.valid).1
  have notPayload : ¬Copy.Within ((stateAddress s).toNat + partOffset)
      (byteCount (remaining records accepted)) a.toNat := by
    unfold Copy.Within at *
    omega
  have notCount : ¬((stateAddress s).toNat + 16 ≤ a.toNat ∧ a.toNat < (stateAddress s).toNat + 24) := by
    unfold Copy.Within partOffset at apart
    omega
  have eq := r.2 a.toNat a.isLt (by simpa using noStack)
  simp only [resultMemory, if_neg notPayload, writeCount, if_neg notCount, byteView,
    BitVec.ofNat_toNat, BitVec.setWidth_eq] at eq
  exact congrArg UInt8.toBitVec eq

theorem afterImage (e : Entry base s records accepted) (r : referenceMatch s t records accepted) :
    HasImage base t.mem := by
  refine Eq.trans ?_ e.wrapper
  unfold memoryImage
  apply List.map_congr_left
  intro i hi
  have code : Span base image.length (base + BitVec.ofNat 64 i) := ⟨i, List.mem_range.mp hi, rfl⟩
  exact congrArg UInt8.ofBitVec (readOutside e r (fun ⟨j,hj,eq⟩ => e.wrapperFrame _ code ⟨j,by omega,eq⟩)
    (fun inside => e.stateWrapper _ inside code))

theorem savedReturn (e : Entry base s records accepted) (r : referenceMatch s t records accepted) :
    t.mem.readSize .q s.regs.rsp = returnedTo s := by
  apply MplexHeader.X86_64.Memory.Agree.readWord
  intro a inside
  obtain ⟨j,hj,eq⟩ := inside
  have within : a = frame s + BitVec.ofNat 64 (80+j) := by
    rw [eq, frame, BitVec.ofNat_add, ← BitVec.add_assoc]
    change _ = s.regs.rsp - 80#64 + 80#64 + _
    rw [BitVec.sub_add_cancel]
  refine readOutside e r ?_ (fun bad => e.stateFrame a bad ⟨80+j,by omega,within⟩)
  rintro ⟨i,hi,same⟩
  have equal := (BitVec.add_right_inj (frame s)).mp (same.symm.trans within)
  have nat := congrArg BitVec.toNat equal
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (show 80+j < 2^64 by omega)] at nat
  omega

private theorem restore (s : Cpu) (live : s.ms = none) :
    let t := step instructions[24]! s
    t.regs = {s.regs with rsp := s.regs.rsp + 72} ∧ t.mem = s.mem ∧
      t.rip = s.rip + 4#64 ∧ t.ms = none := by
  have mask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  rw [show instructions[24]! = (⟨.bin .add .q (.reg .rsp) (.imm 72), 4⟩ : Instr) from rfl]
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Flags.add, Flags.addResult, Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask, mask]

private theorem pop (s : Cpu) (live : s.ms = none) (can : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    let t := step instructions[25]! s
    t.regs = {s.regs with rsp := s.regs.rsp + 8} ∧ t.mem = s.mem ∧
      t.rip = s.mem.readSize .q s.regs.rsp ∧ t.ms = none := by
  rw [show instructions[25]! = (⟨.ret, 1⟩ : Instr) from rfl]
  simp [step, Cpu.stopped, Op.lockIllegal, live, can, Cpu.setReg, Cpu.readMem, Regs.get, Regs.set, Value.writeView]

theorem finish (e : Entry base s records accepted) (h : Ready base s t records accepted)
    (entry : u.rip = site base 24) (running : u.ms = none) (frame' : Copy.X86_64.ABIFrame t u)
    (r : referenceMatch s u records accepted) :
    ∃ v, Retires base (returnTrace base s) u v ∧ ABI s v ∧ referenceMatch s v records accepted := by
  let d := step instructions[24]! u
  let v := step instructions[25]! d
  have code := afterImage e r
  have first : Step base u d (event base 24 Copy.X86_64.quiet) := by
    refine wrapper_step 24 code running entry rfl ?_
    change (⟨u.rip,4,none,none⟩ : Observation) = _
    rw [entry]; rfl
  obtain ⟨regs,mem,pc,live⟩ := restore u running
  have sp : d.regs.rsp = s.regs.rsp := by
    change (step instructions[24]! u).regs.rsp = _
    rw [regs]
    change u.regs.rsp + 72 = _
    rw [frame'.1, h.stack, slot, frame]
    change s.regs.rsp - 80#64 + 0#64 + 8#64 + 72#64 = _
    rw [BitVec.add_zero, BitVec.add_assoc]
    exact BitVec.sub_add_cancel _ _
  have here : d.rip = site base 25 := by
    rw [show d.rip = _ from pc, entry, site, BitVec.add_assoc]
    rfl
  have after : d.mem = u.mem := mem
  have last : Step base d v (event base 25 (some (s.regs.rsp,8),none)) := by
    refine wrapper_step 25 (by rw [after]; exact code) live here rfl ?_
    change (⟨d.rip,1,some (d.regs.rsp,8),none⟩ : Observation) = _
    rw [here,sp]; rfl
  have ret : d.mem.readSize .q d.regs.rsp = returnedTo s := by rw [after, sp, savedReturn e r]
  obtain ⟨regs',mem',pc',live'⟩ := pop d live (by rw [ret]; exact e.returnCanonical)
  have rv : v.regs = {u.regs with rsp := s.regs.rsp + 8} := by rw [show v.regs = _ from regs', sp]; unfold d; rw [regs]
  have vm : v.mem = u.mem := mem'.trans mem
  obtain ⟨_,bx,bp,r12,r13,r14,r15,_⟩ := frame'
  obtain ⟨bx',bp',r12',r13',r14',r15'⟩ := h.kept
  refine ⟨v,.next first (.next last .done), ?_, ?_⟩
  · unfold ABI
    rw [rv]
    exact ⟨rfl, pc'.trans ret, live'.trans e.running.symm, bx.trans bx', bp.trans bp',
      r12.trans r12',r13.trans r13',r14.trans r14',r15.trans r15'⟩
  · unfold referenceMatch
    rw [rv, vm]
    exact r

end Libp2p.QEvDrop.X86_64
