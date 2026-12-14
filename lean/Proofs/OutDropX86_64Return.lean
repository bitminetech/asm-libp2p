import Proofs.OutDropX86_64Enter
import Proofs.OutDropX86_64Result

namespace Libp2p.OutDrop.X86_64

open X86
open MplexHeader (Span Disjoint)
open MplexHeader.X86_64.Memory (Agree)
open VarintPut.X86_64 (Observation)

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

def afterTest (t : Cpu) : Cpu := (logic .q t t.regs.rax).setRip (t.rip + 3)

def returning (base : Val) (s t : Cpu) (i : Nat) : Cpu :=
  { afterTest t with
    rip := site base i
    regs := { t.regs with
      r8 := if 23 ≤ i then state s else t.regs.r8
      r9 := if 24 ≤ i then BitVec.ofNat 64 (length s - count s) else t.regs.r9
      rsp := if 26 ≤ i then s.regs.rsp else slot s 1 }
    flags := if 26 ≤ i then Flags.add .q (slot s 1) 72 (afterTest t).flags else (afterTest t).flags
    mem := if 25 ≤ i then publish s t.mem else t.mem }

theorem slot_plus (s : Cpu) : slot s 1 + 72#64 = s.regs.rsp := by
  rw [← slot_one, BitVec.sub_add_cancel]

theorem testCopy {base : Val} {s t : Cpu}
    (pc : t.rip = resume base) (sp : t.regs.rsp = slot s 1)
    (ok : t.regs.rax = 0) (live : t.ms = none) (code : HasImage base t.mem) :
    Retires base ([20,21].map (wrapperEvent base s)) t (returning base s t 22) := by
  let u := afterTest t
  have next : u.rip = site base 21 := by
    change t.rip + 3 = _
    rw [pc, resume, BitVec.add_assoc]
    rfl
  have f : Cc.eval .ne u.flags = false := by
    simp [u, afterTest, logic, Cpu.setRip, Cpu.setFlags, Flags.logic, Flags.fromResult,
      Cc.eval, Value.isZero, ok, Value.trunc]
  have first : Step base t u (wrapperEvent base s 20) := by
    refine wrapperStep 20 code live pc (instructionEffect20 t live) ?_
    change (⟨t.rip, 3, none, none⟩ : Observation) = _
    rw [pc]
    rfl
  have second : Step base u (returning base s t 22) (wrapperEvent base s 21) := by
    refine wrapperStep 21 code live next ((instructionEffect21 u live).trans ?_) ?_
    · change branch u .ne 13 = _
      unfold branch
      rw [f, if_neg (by decide : ¬ false = true)]
      have pos : u.rip + 2 = site base 22 := by rw [next, site, BitVec.add_assoc]; rfl
      rw [pos]
      simp [returning, ← sp, Cpu.setRip, u, afterTest, logic,
        Cpu.setFlags, Cpu.undefBit]
    · change (⟨u.rip, 2, none, none⟩ : Observation) = _
      rw [next]
      rfl
  exact .next first (.next second (.done _))

theorem fillResult {base : Val} {s t : Cpu} (e : Entry base s)
    (valid : accepts (length s) (count s)) (done : Completed base s t.mem)
    (live : t.ms = none) :
    Retires base ([22,23,24,25].map (wrapperEvent base s)) (returning base s t 22)
      (returning base s t 26) := by
  have stack := completedStack e valid done
  have at8 : t.mem.readSize .q (slot s 8) = state s :=
    (Agree.readWord (fun a h => stack a (slotSpan s 8 h))).trans
      (recall_once base s [] [9,1,2,3,4,5,6] 8 rfl (by decide) (by decide))
  have at9 : t.mem.readSize .q (slot s 9) = BitVec.ofNat 64 (length s - count s) :=
    (Agree.readWord (fun a h => stack a (slotSpan s 9 h))).trans
      (recall_once base s [8] [1,2,3,4,5,6] 9 rfl (by decide) (by decide))
  have a8 : slot s 1 + 56#64 = slot s 8 := stackOffset s 7
  have a9 : slot s 1 + 64#64 = slot s 9 := stackOffset s 8
  have code := completedCode e valid done
  have step22 : Step base (returning base s t 22) (returning base s t 23)
      (wrapperEvent base s 22) := by
    refine wrapperStep 22 code.1 live rfl
      ((instructionEffect22 (returning base s t 22) live).trans ?_) ?_
    · simp [effect, returning, load, store, publish, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
        Value.writeView, Regs.set, site, offsets, BitVec.add_assoc, a8, a9, at8, at9, slot_plus]
      <;> rfl
    · change observe (returning base s t 22) instructions[22]! = _
      simp [observe, VarintPut.X86_64.observe, returning, instructions, sites, wrapperEvent,
        Regs.get, Ea.addr, Ea.offset, a8, a9]
  have step23 : Step base (returning base s t 23) (returning base s t 24)
      (wrapperEvent base s 23) := by
    refine wrapperStep 23 code.1 live rfl
      ((instructionEffect23 (returning base s t 23) live).trans ?_) ?_
    · simp [effect, returning, load, store, publish, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
        Value.writeView, Regs.set, site, offsets, BitVec.add_assoc, a8, a9, at8, at9, slot_plus]
      <;> rfl
    · change observe (returning base s t 23) instructions[23]! = _
      simp [observe, VarintPut.X86_64.observe, returning, instructions, sites, wrapperEvent,
        Regs.get, Ea.addr, Ea.offset, a8, a9]
  have step24 : Step base (returning base s t 24) (returning base s t 25)
      (wrapperEvent base s 24) := by
    refine wrapperStep 24 code.1 live rfl
      ((instructionEffect24 (returning base s t 24) live).trans ?_) ?_
    · simp [effect, returning, load, store, publish, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
        Value.writeView, Regs.set, site, offsets, BitVec.add_assoc, a8, a9, at8, at9, slot_plus]
      <;> rfl
    · change observe (returning base s t 24) instructions[24]! = _
      simp [observe, VarintPut.X86_64.observe, returning, instructions, sites, wrapperEvent,
        Regs.get, Ea.addr, Ea.offset, a8, a9]
  have step25 : Step base (returning base s t 25) (returning base s t 26)
      (wrapperEvent base s 25) := by
    refine wrapperStep 25 code.2 live rfl
      ((instructionEffect25 (returning base s t 25) live).trans ?_) ?_
    · simp [effect, returning, load, store, publish, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
        Value.writeView, Regs.set, site, offsets, BitVec.add_assoc, a8, a9, at8, at9, slot_plus]
      <;> rfl
    · change observe (returning base s t 25) instructions[25]! = _
      simp [observe, VarintPut.X86_64.observe, returning, instructions, sites, wrapperEvent,
        Regs.get, Ea.addr, Ea.offset, a8, a9]
  exact .next step22 (.next step23 (.next step24 (.next step25 (.done _))))

end Libp2p.OutDrop.X86_64
