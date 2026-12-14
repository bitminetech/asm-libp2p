import Proofs.PeerFindX86_64Records

namespace Libp2p.PeerFind.X86_64
open X86
open VarintPut.X86_64 (Observation RelatedPatch ReadEq StateEq applyStateWrites)
open ByteEquality.X86_64 (Peer Spares)
set_option maxRecDepth 6000

open VarintLength.X86_64 (ambient)
open ByteEquality.X86_64 (resultValue)
open ByteComparison.X86_64 (savedMemory resultMemory callsLeaf)
variable {base sp left right x y : Val} {s t : Cpu} {e : Entry} {id : PeerID}

theorem Ready.resultFrame (r : Ready base sp left right x y s) (same calls : Bool) :
    Changes (innerStack sp) 128 s.mem (resultMemory (compareAt base) s (some same) calls) := by
  have frame : Changes (innerStack sp) 128 s.mem
      (if calls then savedMemory (compareAt base) s else s.mem) := by
    cases calls
    · exact Changes.refl _ _ _
    · exact (Changes.refl _ _ _).write 0 (by decide) (r.slot.trans (BitVec.add_zero _).symm)
        (innerReturn base)
  exact frame.write 104 (by decide)
    (r.output.trans (by unfold resultPtr innerStack; simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl))
    (resultValue same)

structure Preserved (s t : Cpu) : Prop where
  sp : t.regs.rsp = s.regs.rsp
  rbx : t.regs.rbx = s.regs.rbx
  rbp : t.regs.rbp = s.regs.rbp
  r12 : t.regs.r12 = s.regs.r12
  r13 : t.regs.r13 = s.regs.r13
  r14 : t.regs.r14 = s.regs.r14
  r15 : t.regs.r15 = s.regs.r15
  env : ambient t = ambient s
  frame : Changes (innerStack s.regs.rsp) 128 s.mem t.mem

set_option maxHeartbeats 1200000 in
theorem checkRecord (pc : s.rip = base + 60) (live : s.ms = none)
    (code : Loaded base s.mem) (h : StackLayout base s.regs.rsp)
    (places : CodeAddresses base)
    (query : Identifier s.regs.rsp s.regs.rbx id s.mem)
    (len : s.regs.rbp = idLength id)
    (record : Record s.regs.rsp s.regs.r12 e s.mem) (used : e.occupancy ≠ 0#32) :
    ∃ t inner, Run base (stageEvents base s.regs.rsp s.regs.r12 ++ inner) s t ∧
      InnerTrace base s.regs.rsp (s.regs.r12 + 24) s.regs.rbx e.id.length id.length inner ∧
      Preserved s t ∧ t.rip = base + 149 ∧ t.ms = none ∧
      t.mem.readSize .q (t.regs.rsp + 80) = resultValue (equalID e.id id) := by
  obtain ⟨size,ident⟩ := record.identifier used
  obtain ⟨u, setup, r, scratch, bx, bp, cursor, count, out, node, env⟩ :=
    stage pc live code h places
  rw [size,len] at r
  have entry := r.entry h places ident.layout query.layout
  have value := r.value (l := e.id) (q := id) (ident.keep scratch).data (query.keep scratch).data
  obtain ⟨t, execute, atReturn, ok, stack, saved, keep, _, memory, read⟩ :=
    run_comparator entry r.link value
  have sp : t.regs.rsp = s.regs.rsp := by rw [stack,r.stack]; exact BitVec.sub_add_cancel _ _
  have frame := scratch.trans (r.resultFrame (equalID e.id id) (callsLeaf u))
  rw [← memory] at frame
  obtain ⟨b,p,c,n,o,k,_⟩ := saved
  refine ⟨t, _, setup.append execute, ⟨u, ⟨entry, r.job, r.lhs, r.rhs, r.output, r.stack,
    r.data.job.1, r.data.job.2⟩, rfl⟩, ⟨sp, b.trans bx, p.trans bp, c.trans cursor, n.trans count,
    o.trans out, k.trans node, keep.trans env, frame⟩, atReturn, ok, ?_⟩
  rw [sp]
  rw [r.output] at read
  exact read

#print axioms checkRecord

end Libp2p.PeerFind.X86_64
