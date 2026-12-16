import Proofs.GSSendSubX86_64Call
namespace Libp2p.GSSendSub.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}




def work (s : Cpu) (q : Request) (x : Word) :=
  innerBytes s x ∨ stateBytes s q x ∨ Region s.regs.rsi 40 x

theorem workInside (s : Cpu) (q : Request) (x : Word) (h : work s q x) : footprint s q x := by
  rcases h with z|z|z
  · exact .inr z
  · exact .inl (.inr (.inl z))
  · exact .inl (.inr (.inr (by
      obtain ⟨i,hi,rfl⟩ := z
      exact ⟨i,by omega,rfl⟩)))

theorem fullImage (e : Boundary r b s q) {m : Mem} (h : Stable (footprint s q) s.mem m) :
    ImageLoaded b m := by
  unfold ImageLoaded
  rw [←e.codeImage]
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  exact h _ fun hz => (e.separate _ hz).1 ⟨i,List.mem_range.mp hi,rfl⟩

theorem submittedStable (b : Word) (s : Cpu) (q : Request) :
    Stable (footprint s q) s.mem (submitted b s q) :=
  widen (submittedOk b s q) (fun x h => .inl (inside s q x h))

structure Reserved (b : Word) (s : Cpu) (q : Request) : Prop where
  stable : Stable (work s q) (submitted b s q) (allocated b s q)
  placeRead : peek (allocated b s q) (s.regs.rsi+8) = place q
  chunkRead : peek (allocated b s q) s.regs.rsi = GSRpc.chunk (rpc q)

theorem Reserved.full (h : Reserved b s q) : Stable (footprint s q) s.mem (allocated b s q) :=
  thenWrite (submittedStable b s q) (widen h.stable (workInside s q))

theorem Reserved.peer (e : Boundary r b s q) (h : Reserved b s q) :
    peek (allocated b s q) (s.regs.rsi+40) = word q.push.peer := by
  refine (kept h.stable ?_).trans (held e)
  intro x hx
  have req := requestRange (j:=40) (by decide) hx
  rintro (z|z|z)
  · exact (e.inner x z).2.2 req
  · exact e.unaliased x (.inr z) req
  obtain ⟨⟨i,hi⟩,rfl⟩ := hx
  obtain ⟨j,hj,he⟩ := z
  simp only [BitVec.add_assoc,BitVec.add_right_inj] at he
  bv_omega

theorem Reserved.topic (e : Boundary r b s q) (h : Reserved b s q) :
    peek (allocated b s q) (s.regs.rsi+48) = q.topic := by
  refine (kept h.stable ?_).trans (topicHeld e)
  intro x hx
  have req := requestRange (j:=48) (by decide) hx
  rintro (z|z|z)
  · exact (e.inner x z).2.2 req
  · exact e.unaliased x (.inr z) req
  obtain ⟨⟨i,hi⟩,rfl⟩ := hx
  obtain ⟨j,hj,he⟩ := z
  simp only [BitVec.add_assoc,BitVec.add_right_inj] at he
  bv_omega

theorem Reserved.wants (e : Boundary r b s q) (h : Reserved b s q) :
    peek (allocated b s q) (s.regs.rsi+64) = flag (wants q) := by
  refine (kept h.stable ?_).trans (wantsHeld e)
  intro x hx
  have req := requestRange (j:=64) (by decide) hx
  rintro (z|z|z)
  · exact (e.inner x z).2.2 req
  · exact e.unaliased x (.inr z) req
  obtain ⟨⟨i,hi⟩,rfl⟩ := hx
  obtain ⟨j,hj,he⟩ := z
  simp only [BitVec.add_assoc,BitVec.add_right_inj] at he
  bv_omega

theorem Reserved.sends (e : Boundary r b s q) (h : Reserved b s q) :
    peek (allocated b s q) (s.regs.rsi+72) = flag (sends q) := by
  refine (kept h.stable ?_).trans (sendsHeld e)
  intro x hx
  have req := requestRange (j:=72) (by decide) hx
  rintro (z|z|z)
  · exact (e.inner x z).2.2 req
  · exact e.unaliased x (.inr z) req
  obtain ⟨⟨i,hi⟩,rfl⟩ := hx
  obtain ⟨j,hj,he⟩ := z
  simp only [BitVec.add_assoc,BitVec.add_right_inj] at he
  bv_omega

theorem Reserved.inner (e : Boundary r b s q) (h : Reserved b s q) :
    peek (allocated b s q) (s.regs.rsi+56) = inner q := by
  refine (kept h.stable ?_).trans (innerHeld e)
  intro x hx
  have req := requestRange (j:=56) (by decide) hx
  rintro (z|z|z)
  · exact (e.inner x z).2.2 req
  · exact e.unaliased x (.inr z) req
  obtain ⟨⟨i,hi⟩,rfl⟩ := hx
  obtain ⟨j,hj,he⟩ := z
  simp only [BitVec.add_assoc,BitVec.add_right_inj] at he
  bv_omega

theorem received {q : GSRpc.Request} (e : GSRpc.X86_64.Boundary r b s q) :
    peek (GSRpc.X86_64.result b s q) (s.regs.rsi+8) = GSRpc.place q ∧
    peek (GSRpc.X86_64.result b s q) s.regs.rsi = GSRpc.chunk q := by
  rw [←GSRpc.X86_64.doneEq]
  refine ⟨readStored _ _ _,?_⟩
  refine (freshWord (m:=GSRpc.X86_64.encoded b s q) (x:=s.regs.rsi) (y:=s.regs.rsi+8) (GSRpc.place q) ?_).trans ?_
  · exact fun _ h => apart (p:=s.regs.rsi) (i:=0) (j:=8) (by decide) (by decide) (by decide)
      (by simpa [word,GSRpc.word,GSAlloc.word] using h)
  refine (kept (GSRpc.X86_64.encodedOk e) ?_).trans (GSRpc.X86_64.receipt e)
  exact fun x hx hz => e.unaliased x (.inr hz) (GSRpc.X86_64.baseRange hx)

theorem reserved (a : Args s t (b+56720) (b+103) (submitted b s q)) (h : GSRpc.X86_64.Boundary r (b+56720) t (rpc q)) :
    GSRpc.X86_64.result (b+56720) t (rpc q) = allocated b s q ∧ Reserved b s q := by
  have out : GSRpc.X86_64.result (b+56720) t (rpc q) = allocated b s q := by
    unfold GSRpc.X86_64.result GSRpc.X86_64.spills GSRpc.X86_64.frame GSRpc.X86_64.slot allocated reserve
    simp only [a.stack,a.memory,a.state,a.request,submitted,GSRpc.X86_64.write,write]
    rfl
  have st := GSRpc.X86_64.finalOk h
  have data := received h
  rw [a.memory,out] at st
  rw [out,a.request] at data
  refine ⟨out,?_,data.1,data.2⟩
  apply widen st
  simp only [GSRpc.X86_64.owned,GSRpc.X86_64.stateBytes,GSRpc.X86_64.localBytes,GSRpc.X86_64.frame,
    GSRpc.X86_64.requestBytes,a.state,a.request,a.stack]
  exact fun _ z => z

end Libp2p.GSSendSub.X86_64
