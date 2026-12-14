import Proofs.QAckedX86_64Setup
import Proofs.QAckedX86_64Arithmetic
import Proofs.PeerX86_64Gate

namespace Libp2p.QAcked.X86_64

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree)
open Peer.X86_64 (testRax test_rax test_zero)

variable [placement : Placement]

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2300000

def lookupMemory (base : Val) (s : Cpu) (q : QStreamOf.Lookup) : Mem :=
  (spent base s 8).writeSize .q (slot s 6) (BitVec.ofNat 64 q.result)

omit placement in
theorem lookup_agree (base : Val) (s : Cpu) (q : QStreamOf.Lookup) {p : Val} {n : Nat}
    (apart : Disjoint p n (frame s) 120) : Agree (lookupMemory base s q) s.mem p n := by
  apply Agree.writeWord (spent_agree base s 8 apart)
  exact fun a data stack => apart a data (slot_within 6 stack)

theorem lookup_loaded {base : Val} {s : Cpu} {q : QStreamOf.Lookup} (e : Entry base s q) :
    HasImage base (lookupMemory base s q) := by
  unfold HasImage memoryImage
  refine Eq.trans ?_ e.wrapper
  apply List.map_congr_left
  intro i hi
  rw [lookup_agree base s q e.wrapperFrame _ ⟨i, List.mem_range.mp hi, rfl⟩]

structure UpdateInput (base : Val) (s t : Cpu) (q : QStreamOf.Lookup) : Prop where
  live : t.ms = none
  pc : t.rip = site base 15
  mem : t.mem = lookupMemory base s q
  rsp : t.regs.rsp = frame s + 8#64
  rbx : t.regs.rbx = ack s
  r12 : t.regs.r12 = node s
  ambient : VarintLength.X86_64.ambient t = VarintLength.X86_64.ambient s
  oracle : t.oracle.bits = s.oracle.bits

theorem lookup_exact {base : Val} {s t : Cpu} {q : QStreamOf.Lookup}
    (h : LookupExit (ready base s) t q) : UpdateInput base s t q := by
  refine ⟨h.running, ?_, h.memory, h.rsp, h.saved .rbx (by simp), h.saved .r12 (by simp),
    h.ambient, h.oracle⟩
  rw [h.rip]
  change (spent base s 8).readSize .q (frame s) = base + 46#64
  exact continuation_word base s

def updatedEntry (base : Val) (q : QStreamOf.Lookup) (t : Cpu) : Cpu :=
  let loaded := (t.setReg .q .rax (BitVec.ofNat 64 q.result)).setRip (site base 16)
  (testRax loaded).setRip (if q.result = 0 then site base 25 else site base 18)

theorem reaches_update {base : Val} {s t : Cpu} {q : QStreamOf.Lookup}
    (e : Entry base s q) (h : UpdateInput base s t q) :
    Retires base [(site base 15, [(false, slot s 6, 8)]), (site base 16, []), (site base 17, [])]
      t (updatedEntry base q t) := by
  let a := (t.setReg .q .rax (BitVec.ofNat 64 q.result)).setRip (site base 16)
  let b := testRax a
  have image : HasImage base t.mem := h.mem.symm ▸ lookup_loaded e
  have addr : t.regs.rsp + 40#64 = slot s 6 := by
    rw [h.rsp, BitVec.add_assoc]
    rfl
  have read : t.mem.readSize .q (slot s 6) = BitVec.ofNat 64 q.result := by
    rw [h.mem, lookupMemory, readSize_writeSize_q]
  have first : Retires base [(site base 15, [(false, slot s 6, 8)])] t a := by
    apply one 15 h.live h.pc image
    · refine (load_word t h.live .rax .rsp 40 5).trans ?_
      change (t.setReg .q .rax (t.mem.readSize .q (t.regs.rsp + 40#64))).setRip (t.rip + 5#64) = _
      rw [addr, read, h.pc]
      change (t.setReg .q .rax _).setRip (base + 46#64 + 5#64) = _
      rw [BitVec.add_assoc]
      rfl
    · change QStreamOf.X86_64.observation t ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩ = _
      simp [QStreamOf.X86_64.observation, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get, h.pc, addr]
  have second : Retires base [(site base 16, [])] a b := by
    apply one 16 (s := a) h.live rfl image
    · exact test_rax a h.live
    · rfl
  have pc : b.rip = site base 17 := by
    change base + 51#64 + 3#64 = base + 54#64
    rw [BitVec.add_assoc]
    rfl
  have final : Retires base [(site base 17, [])] b (updatedEntry base q t) := by
    apply one 17 (s := b) h.live pc image
    · change step ⟨.jcc .e 31, 2⟩ b = b.setRip (if q.result = 0 then site base 25 else site base 18)
      have zero : b.flags.zf = (BitVec.ofNat 64 q.result == 0#64) := by
        rw [test_zero]
        simp [a, Cpu.setRip, Cpu.setReg, Regs.set, Value.writeView, Value.trunc, Size.mask]
      have miss : b.rip + 2#64 + 31#64 = site base 25 := by
        rw [pc]
        change base + 54#64 + 2#64 + 31#64 = base + 87#64
        simp only [BitVec.add_assoc]
        rfl
      have hit : b.rip + 2#64 = site base 18 := by
        rw [pc]
        change base + 54#64 + 2#64 = base + 56#64
        rw [BitVec.add_assoc]
        rfl
      by_cases absent : q.result = 0
      · have taken : b.flags.zf = true := by simp [zero, absent]
        simp [step, Cpu.stopped, show b.ms = none from h.live, Op.lockIllegal, Cc.eval, taken,
          miss, absent, Cpu.setRip, Cpu.setRipChecked, show canonical (site base 25) = true from e.jumpCanonical]
      · have taken : b.flags.zf = false := by simp [zero, result_word, absent]
        simp [step, Cpu.stopped, show b.ms = none from h.live, Op.lockIllegal, Cc.eval, taken,
          hit, absent]
    · change (b.rip, []) = _
      rw [pc]
  exact first.append (second.append final)

end Libp2p.QAcked.X86_64
