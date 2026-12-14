import Proofs.PeerFindX86_64Checked

namespace Libp2p.PeerFind.X86_64
open X86
open VarintPut.X86_64 (Observation RelatedPatch ReadEq StateEq applyStateWrites)
open ByteEquality.X86_64 (Peer Spares)
set_option maxRecDepth 6000

open VarintLength.X86_64 (ambient)
open ByteEquality.X86_64 (resultValue)

structure Context (base : Val) (id : PeerID) (s : Cpu) : Prop where
  code : Loaded base s.mem
  stack : StackLayout base s.regs.rsp
  query : Identifier s.regs.rsp s.regs.rbx id s.mem
  len : s.regs.rbp = idLength id
  live : s.ms = none

variable {base : Val} {id : PeerID} {e : Entry} {s t : Cpu}

def branchPC (base : Val) (same : Bool) := if same then base + 159 else base + 167

theorem Attempt.bound {sp row q : Val} {events : List Observation}
    (h : Attempt base sp row q id e events) : events.length ≤ 494 := by
  unfold Attempt at h
  split at h
  · rw [h]; exact (by decide : 4 ≤ 494)
  · obtain ⟨inner, trace, rfl⟩ := h
    have n := trace.bound (id := e.id)
    simp only [List.length_append]
    change 4 + (15 + inner.length) + 3 ≤ 494
    omega

theorem decision (base : Val) (r : Regs) (m : Mem) (same : Bool)
    (code : HasImage base m) (places : Targets base)
    (h : m.readSize .q (r.rsp + 80) = resultValue same) :
    Block base (base + 149) r m (decideEvents base r.rsp) (branchPC base same)
      {r with rax := resultValue same} m := by
  have b := (site33 base r m).thenBlock (site34 _ _ _ places.skip) code
  rw [h] at b
  cases same <;> simpa [branchPC, resultValue, decideEvents] using b

set_option maxHeartbeats 1200000 in
theorem attempt (ctx : Context base id s) (places : Targets base)
    (pc : s.rip = base + 43) (nonempty : s.regs.r13 ≠ 0)
    (record : Record s.regs.rsp s.regs.r12 e s.mem) :
    ∃ t events, Run base events s t ∧ Attempt base s.regs.rsp s.regs.r12 s.regs.rbx id e events ∧
      Preserved s t ∧ t.rip = branchPC base (qualifies id e) ∧ t.ms = none := by
  have check := site14 base s.regs s.mem places.miss
  rw [if_neg nonempty] at check
  have test := check.thenBlock (site16 _ _ _ places.skip) ctx.code.wrapper
  simp only [record.vacant] at test
  obtain ⟨w, front, ⟨pos, live, regs, mem⟩, env⟩ :=
    test s ⟨pc, ctx.live, rfl, rfl⟩ ctx.code.wrapper
  by_cases empty : e.occupancy = 0#32
  · refine ⟨w, inspectEvents base s.regs.r12, front, ?_, ?_, ?_, live⟩
    · simp [Attempt, empty]
    · constructor
      all_goals first | exact env | rw [regs] | rw [mem]; exact Changes.refl _ _ _
    · simpa [empty, qualifies, branchPC] using pos
  · rw [if_neg empty] at pos
    obtain ⟨u, inner, run, trace, saved, atResult, ok, result⟩ :=
      checkRecord (id := id) (e := e) pos live (mem ▸ ctx.code) (by rw [regs]; exact ctx.stack)
        places.toCodeAddresses (by rw [regs,mem]; exact ctx.query)
        (by rw [regs]; exact ctx.len) (by rw [regs,mem]; exact record) empty
    have frame := saved.frame
    rw [regs,mem] at frame
    have loaded := ctx.code.keep ctx.stack.code frame
    obtain ⟨t, last, ⟨dest, go, final, m⟩, kept⟩ :=
      decision base u.regs u.mem _ loaded.wrapper places result u
        ⟨atResult,ok,rfl,rfl⟩ loaded.wrapper
    have sp : u.regs.rsp = s.regs.rsp := by rw [saved.sp,regs]
    rw [regs] at run trace
    rw [sp] at last
    change Run base (inspectEvents base s.regs.r12) s w at front
    refine ⟨t, _, (front.append run).append last, ?_, ?_, ?_, go⟩
    · unfold Attempt; rw [if_neg empty]; exact ⟨inner,trace,rfl⟩
    · refine ⟨?_,?_,?_,?_,?_,?_,?_,kept.trans (saved.env.trans env),?_⟩
      all_goals first | rw [m]; exact frame | simp only [final,saved.sp,saved.rbx,saved.rbp,
        saved.r12,saved.r13,saved.r14,saved.r15,regs]
    · simpa [qualifies,bne_iff_ne.mpr empty] using dest

end Libp2p.PeerFind.X86_64
