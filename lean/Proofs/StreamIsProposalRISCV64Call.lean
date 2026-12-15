import Proofs.StreamIsProposalRISCV64Loop

namespace Libp2p.StreamIsProposal.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

theorem mismatch {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q)
    (live : Live p s base t 19) (inv : Saved s t state query out q) :
    ∃ u, Prefix p base stop state query out q t [event base 19] u ∧
      Live p s base u 20 ∧ Found s u out 0 := by
  have h := constant_prefix b live.stable live.image 19 live.pc (.Regidx 17) .x17
    (by decide) rfl 0 rfl put17
  rw [observe_quiet _ _ _ (by decide)] at h
  refine ⟨_,h,live.written .x17 _ rfl rfl,inv.mem,?_,?_⟩
  · simp (disch := decide) only [writeAdvanced,finishAt,prepared,read_put_other,inv.outAt]
  · exact read_written_same _ _ _ _ _ (by decide)

theorem comparison {p : Placement} {s : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) :
    ∃ u, Prefix p base stop state query out q s (headerTrace base state query ++
      compareTrace base (proposal query q) state q) u ∧
      Live p s base u 20 ∧ Found s u out (reference q) := by
  obtain ⟨t,start,live,inv⟩ := setup b
  obtain ⟨m13,step,l13,cur⟩ := testEntry b live inv
  have pre : Prefix p base stop state query out q s (headerTrace base state query) m13 :=
    start.append step
  by_cases len : q.entry.length = q.count
  · rw [if_pos len] at l13
    have h13 := constant_prefix b l13.stable l13.image 10 l13.pc (.Regidx 6) .x6
      (by decide) rfl 0 rfl put6
    rw [observe_quiet _ _ _ (by decide)] at h13
    let m14 := writeAdvanced base 10 m13 .x6 0#64
    have l14 : Live p s base m14 11 := l13.written .x6 _ rfl rfl
    have zero : m14.regs.get? .x6 = some (BitVec.ofNat 64 0) := read_written_same _ _ _ _ _ (by decide)
    have saved : Saved s m14 state query out q := by
      refine ⟨cur.mem,?_,?_,?_,?_,?_⟩
      all_goals simp (disch := decide) only [m14,writeAdvanced,finishAt,prepared,read_put_other,
        cur.outAt,cur.cursor,cur.count,cur.data,cur.flag]
    obtain ⟨u,check,atEnd,post⟩ := bytes (xs := name q) (ys := q.entry.name) b l14 saved zero
      len.symm (by simp) (by simp [len])
      (by simpa using b.data.2.2.2.1) (by simpa using b.data.2.2.2.2)
    simp only [BitVec.add_zero] at check
    by_cases eq : q.entry.name = name q
    · rw [if_pos eq.symm] at atEnd
      simp only [reference,compareTrace,if_pos eq,if_pos len,List.append_nil]
      exact ⟨u,pre.append (h13.append check),atEnd,post.mem,post.outAt,post.flag⟩
    · rw [if_neg (Ne.symm eq)] at atEnd
      obtain ⟨z,tail,done,found⟩ := mismatch b atEnd post
      simp only [reference,compareTrace,if_neg eq,if_pos len]
      exact ⟨z,pre.append ((h13.append check).append tail),done,found⟩
  · rw [if_neg len] at l13
    have miss : q.entry.name ≠ name q := fun eq => len (by simpa using congrArg List.length eq)
    obtain ⟨z,tail,done,found⟩ := mismatch b l13 cur
    simp only [reference,compareTrace,if_neg miss,if_neg len,List.nil_append]
    exact ⟨z,pre.append tail,done,found⟩

theorem call {p : Placement} {s : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) :
    ∃ final, ClosedExecution base stop (PeerSafe p base state query out stop q)
      s (publicTrace base state query out q) final ∧ Stable p s final ∧
      final.regs.get? .x10 = some 0#64 ∧ final.mem = (expected p s out q).mem := by
  obtain ⟨u,steps,located,found⟩ := comparison b
  have h26 := store_prefix b 20 located (word := reference q) (ptr := out)
    (.Regidx 17) (.Regidx 12) 0 rfl (BitVec.add_zero _)
    (fun v regs => reg12 v _ (prep_read found.outAt regs (by decide)))
    (fun v regs => reg17 v _ (prep_read found.result regs (by decide)))
  rw [observe20 _ _ _ found.outAt] at h26
  let m27 := stored 20 base (p.physical out) (reference q) u
  have l27 : Live p s base m27 21 := located.stored_next b _ rfl
  obtain ⟨final,run,stable,status,mem⟩ := finish b 21 22 l27 0 rfl rfl rfl (by decide) (by decide)
  refine ⟨final,steps _ _ (h26 _ _ run),stable,status,?_⟩
  exact mem.trans (stored_memory (p := p) 20 base out (reference q) found.mem)

end Libp2p.StreamIsProposal.RISCV64
