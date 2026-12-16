import Proofs.GSSendPartialX86_64Check
namespace Libp2p.GSSendPartial.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}




def atPayload (s : Cpu) (q : Request) := GSSendPartial.address s.regs.rdi q
def bytes (b : Word) (s : Cpu) (q : Request) :=
  GSRpc.emit Mem.write (atPayload s q) (allocated b s q) (payload q)

theorem payloadOwned (v : Valid q) (nz : place q ≠ 0) {i : Nat} (hi : i < (payload q).length) :
    stateBytes s q (atPayload s q+word i) := by
  have h := span v nz
  refine asRegion.mp ⟨⟨(place q).toNat + i,by omega⟩,?_⟩
  simp [atPayload,GSSendPartial.address,word,GSRpc.word,GSAlloc.word,BitVec.ofNat_add,BitVec.add_assoc]

theorem bytesStable (v : Valid q) (nz : place q ≠ 0) (b : Word) (s : Cpu) :
    Stable (stateBytes s q) (allocated b s q) (bytes b s q) := by
  apply GSRpc.X86_64.emitStable _ (unchanged _ _)
  intro i hi
  exact payloadOwned v nz hi

theorem peerAfter (e : Boundary r b s q) (z : Reserved b s q) (nz : place q ≠ 0) :
    peek (bytes b s q) (s.regs.rsi+40) = word q.push.peer :=
  (kept (bytesStable e.valid nz b s) (fun x h st =>
    e.unaliased x (.inr st) (requestRange (j:=40) (by decide) h))).trans (z.peer e)

theorem fillEq (b : Word) (s : Cpu) (q : Request) :
    filled b s q = poke (bytes b s q) (s.regs.rsi+8) (word q.push.peer) := by
  simp only [filled,fill,poke,bytes,atPayload]

theorem fillStable (v : Valid q) (nz : place q ≠ 0) (b : Word) (s : Cpu) :
    Stable (work s q) (allocated b s q) (filled b s q) := by
  have z := widen (bytesStable v nz b s) (Q:=work s q) (fun _ h => .inr (.inl h))
  rw [fillEq]
  exact changed z (s.regs.rsi+8) (word q.push.peer) (fun _ h => .inr (.inr (asRegion.mp (subrange 8 (by decide) h))))

theorem offeredStable (v : Valid q) (nz : place q ≠ 0) (z : Reserved b s q) :
    Stable (footprint s q) s.mem (offered b s q) := by
  have st := thenWrite z.full (widen (fillStable v nz b s) (workInside s q))
  exact changed st (frame s) (b+235) (fun _ h => .inl (.inl (stackBase h)))

theorem receipt (e : Boundary r b s q) (z : Reserved b s q) (nz : place q ≠ 0) :
    peek (filled b s q) s.regs.rsi = GSRpc.chunk (rpc q) := by
  rw [fillEq]
  refine (freshWord (m:=bytes b s q) (x:=s.regs.rsi) (y:=s.regs.rsi+8) (word q.push.peer) ?_).trans ?_
  · intro x hx
    apply apart (p:=s.regs.rsi) (i:=0) (j:=8) (by decide) (by decide) (by decide)
    simpa [word,GSRpc.word,GSAlloc.word] using hx
  exact (kept (bytesStable e.valid nz b s) (fun x h st =>
    e.unaliased x (.inr st) (baseRange h))).trans z.chunkRead

theorem pushInput (e : Boundary r b s q) (nz : place q ≠ 0) (z : Reserved b s q) :
    GSPush.Inputs (peek (offered b s q)) s.regs.rdi s.regs.rsi q.push := by
  apply pushInputs e.valid nz (e.metadata nz)
  · refine (freshWord (m:=filled b s q) (x:=s.regs.rsi) (y:=frame s) (b+235) ?_).trans (receipt e z nz)
    exact fun x h w => e.unaliased x (.inl (stackBase w)) (baseRange h)
  · refine (freshWord (m:=filled b s q) (x:=s.regs.rsi+8) (y:=frame s) (b+235) ?_).trans ?_
    · exact fun x h w => e.unaliased x (.inl (stackBase w)) (requestRange (j:=8) (by decide) h)
    unfold filled fill peek read write
    exact readStored _ _ _

end Libp2p.GSSendPartial.X86_64
