import Proofs.OnSentX86_64Hit
import Requirements.OnSentX86_64Equal

namespace Libp2p.OnSent.X86_64

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree readWord_disjoint)
open VarintLength.X86_64 (ambient)

set_option maxRecDepth 12000
set_option maxHeartbeats 2800000
set_option linter.unusedSimpArgs false

variable {base : Val} {s t v : Cpu} {extent : Nat} {g : Conn.Geometry}

structure Serial (base : Val) (s : Cpu) (g : Conn.Geometry) (t : Cpu) : Prop where
  run : Run base s g t
  value : t.regs.rax = status (changed s g)
  mem : t.mem = finalMemory base s g
  pc : t.rip = s.mem.readSize .q s.regs.rsp
  stack : t.regs.rsp = s.regs.rsp + 8#64
  ms : t.ms = none
  saved : kept t = kept s

theorem serial (e : Entry base s extent g) : ∃ t, Serial base s g t := by
  obtain ⟨mid, r⟩ := invoke_lookup e
  have body : ∃ v, Retires base (bodyEvents base s g) (select mid) v ∧ Ready base s g v := by
    by_cases zero : lookupOffset s g = 0
    · exact miss e r zero
    · exact hit e r zero
  obtain ⟨k, path, ready⟩ := body
  let a := effect 20 k
  let b := effect 21 a
  have pc : a.rip = site base 21 := by
    change k.rip + 4 = _
    rw [ready.pc]
    simp [site, offsets, BitVec.add_assoc]
  have sp : a.regs.rsp = s.regs.rsp := by
    change k.regs.rsp + 56#64 = _
    rw [ready.sp, frame, BitVec.sub_add_cancel]
  have ret : a.mem.readSize .q a.regs.rsp = s.mem.readSize .q s.regs.rsp := by
    rw [sp]
    exact ready.caller
  have can : canonical (a.mem.readSize .q a.regs.rsp) = true := ret.symm ▸ e.returnPC
  have edge20 : Step base k a (site base 20, []) := by
    refine wrapper_step 20 ready.image ready.live ready.pc (instructionEffect20 k ready.live) ?_
    exact congrArg (fun p => (p, [])) ready.pc
  have edge21 : Step base a b (site base 21, [(false, s.regs.rsp, 8)]) := by
    refine wrapper_step (s := a) 21 ready.image ready.live pc (instructionEffect21 a ready.live can) ?_
    change (a.rip, [(false, a.regs.rsp, 8)]) = _
    rw [pc, sp]
  refine ⟨b, ?_, ready.value, ready.mem, ret, ?_, ready.live, ready.saved⟩
  · have last : Retires base [(site base 20, []), (site base 21, [(false, s.regs.rsp, 8)])] k b :=
      .next edge20 (.next edge21 (.done _))
    have suffix := ((decision e r).1.append path).append last
    unfold Run fullTrace
    apply r.ran.append
    unfold returnTrace
    unfold bodyEvents changed hitEvents at suffix
    exact suffix
  · change a.regs.rsp + 8#64 = _
    rw [sp]

end Libp2p.OnSent.X86_64
