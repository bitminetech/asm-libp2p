import Proofs.PeerFindARM64Invoke

namespace Libp2p.PeerFind.ARM64
open Arm64
open ByteEquality.ARM64 (Event)
open MplexHeader (Disjoint Span subspan)
open MplexHeader.ARM64.Memory (Agree write64_canRead)
open Discv5.Baseline (Region)
set_option maxRecDepth 6000
set_option maxHeartbeats 2200000

def CallTrace (base sp slot ptr : Address) (l r : Nat) (events : List Event) : Prop :=
  ∃ t, ByteComparison.ARM64.Entry (compareAt base) t ∧
    Prepared base (slot + 24#64) ptr t ∧ t.sp = sp ∧
    ByteEquality.ARM64.descriptor t =
      ⟨48#64,0#64,48#64,0#64,BitVec.ofNat 64 l⟩ ∧
    ByteComparison.ARM64.rightLength t = BitVec.ofNat 64 r ∧
    events = ByteComparison.ARM64.invocationEvents (compareAt base) t

theorem CallTrace.unique {base sp slot ptr : Address} {l r : Nat} {a b : List Event}
    (x : CallTrace base sp slot ptr l r a) (y : CallTrace base sp slot ptr l r b) :
    a = b := by
  obtain ⟨s,es,ps,ss,ds,rs,rfl⟩ := x
  obtain ⟨t,et,pt,st,dt,rt,rfl⟩ := y
  exact ByteComparison.ARM64.invocation_public_trace es et
    ⟨ds.trans dt.symm, rs.trans rt.symm,by rw [ps.job,pt.job,ss,st],ps.a.trans pt.a.symm,
      ps.b.trans pt.b.symm,by rw [ps.out,pt.out,ss,st],ss.trans st.symm⟩

theorem CallTrace.bound {base sp slot ptr : Address} {l r : Nat} {a : List Event}
    (x : CallTrace base sp slot ptr l r a) (h : l ≤ 48) : a.length ≤ 372 := by
  obtain ⟨s,es,_,_,ds,_,rfl⟩ := x
  have k := ByteComparison.ARM64.trace_count es
  rw [ds] at k
  simp only [BitVec.toNat_ofNat] at k
  omega

private theorem id_eq {a b : PeerID} (x : a.bytes = b.bytes) (y : a.length = b.length) :
    a = b := by
  cases a; cases b
  simp_all

private theorem length_word {a : Address} {n : Nat} (h : a.toNat = n) :
    a = BitVec.ofNat 64 n := by rw [← h]; simp

theorem from_ids (base : Address) (s : State) (l r : PeerID)
    (sl : StoresID s.mem (s.readReg64 cursor + 24#64)
      (s.mem.read64 (s.readReg64 cursor + 16#64)) l)
    (sr : StoresID s.mem (s.readReg64 query) (s.readReg64 queryLength) r)
    (gl : IDGrant s.sp (s.readReg64 cursor + 24#64) s.mem)
    (gr : IDGrant s.sp (s.readReg64 query) s.mem) :
    ByteComparison.ARM64.outcome (inputState base s) = some (equalID l r) := by
  have lenL := show (s.mem.read64 (s.readReg64 cursor + 16#64)).toNat ≤ 48 by rw [sl.length]; exact l.lengthFits
  have lenR := show (s.readReg64 queryLength).toNat ≤ 48 by rw [sr.length]; exact r.lengthFits
  have a : leftID s lenL = l := id_eq sl.bytes sl.length
  have b : rightID s lenR = r := id_eq sr.bytes sr.length
  exact (comparator_outcome base s lenL lenR (upper_away gl.separate)
    (upper_away gr.separate)).trans (by rw [a,b])

theorem compare_ids {base : Address} (s : State) (l r : PeerID)
    (pc : s.pc = site base 17) (live : s.status = .Running)
    (st : StackGrant s.sp s.mem) (c : CodeGrant base s.sp s.mem)
    (read : s.mem.canRead (s.readReg64 cursor + 16#64) 8 = true)
    (sl : StoresID s.mem (s.readReg64 cursor + 24#64)
      (s.mem.read64 (s.readReg64 cursor + 16#64)) l)
    (sr : StoresID s.mem (s.readReg64 query) (s.readReg64 queryLength) r)
    (gl : IDGrant s.sp (s.readReg64 cursor + 24#64) s.mem)
    (gr : IDGrant s.sp (s.readReg64 query) s.mem) :
    ∃ t events,
      CallTrace base s.sp (s.readReg64 cursor) (s.readReg64 query) l.length r.length events ∧
      Run base (setupEvents base (s.readReg64 cursor) s.sp ++ events) s t ∧
      t.pc = site base 32 ∧ LoopKept s t ∧ Changes s.sp s.mem t.mem ∧
      t.mem.read64 (s.sp + 144#64) = ByteEquality.ARM64.resultValue (equalID l r) := by
  obtain ⟨run,kept⟩ := before_call s pc live st c read
  obtain ⟨prep,delta,desc,len⟩ := input_facts s live kept
  let u := inputState base s
  have ch : FrameChanges u.sp s.mem u.mem := by
    rw [show u.sp = s.sp from kept.sp]; exact delta.toFrameChanges
  have stack : StackGrant u.sp s.mem := by rw [show u.sp = s.sp from kept.sp]; exact st
  have code : CodeGrant base u.sp s.mem := by rw [show u.sp = s.sp from kept.sp]; exact c
  have entry := ready_comparison prep (ch.stack stack) (ch.code code)
    (ch.buffer (by rw [show u.sp = s.sp from kept.sp]; exact gl))
    (ch.buffer (by rw [show u.sp = s.sp from kept.sp]; exact gr))
  obtain ⟨t,run',ret,k,d,w⟩ := after_call prep entry (from_ids base s l r sl sr gl gr)
  refine ⟨t,_,⟨u,entry,prep,kept.sp,?_,?_,rfl⟩,run.append run',ret,kept.trans k,?_,?_⟩
  · rw [desc,length_word sl.length]
  · exact len.trans (length_word sr.length)
  · rw [kept.sp] at d
    exact delta.trans d
  · rw [kept.sp] at w; exact w

#print axioms compare_ids
#print axioms CallTrace.unique
end Libp2p.PeerFind.ARM64
