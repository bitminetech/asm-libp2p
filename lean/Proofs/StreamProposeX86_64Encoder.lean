import Requirements.StreamProposeX86_64Equal
import Proofs.StreamProposeX86_64Select
namespace Libp2p.StreamPropose.X86_64
open X86 hiding Region
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {m n : Mem} {r : Rights} {b : Val} {s t u : Cpu} {q : Request}
open StreamQueue (Bytes Clear)
open StreamQueue.X86_64 (self weaken keep wordStable byteStable)


theorem retireUnique {xs ys} (h : GsProposal.X86_64.Retires b xs s t)
    (g : GsProposal.X86_64.Retires b ys s u) (len : xs.length = ys.length) : t = u := by
  induction h generalizing u ys with
  | done => cases g <;> simp_all
  | next p _ ih =>
    cases g with
    | done => simp at len
    | next p' g' =>
      cases p with
      | exec _ _ fi =>
        cases p' with
        | exec _ _ fj =>
          rw [Option.some.inj (fj.symm.trans fi)] at g'
          exact ih g' (Nat.succ.inj len)

theorem selectorUnique (h : GsProposal.X86_64.Run b s t) (g : GsProposal.X86_64.Run b s u) : t = u :=
  retireUnique h g rfl

theorem inputWords (e : Boundary r b s q) (side : q.proposals = 0) (h : SelectArgs b s t q) :
    GsProposal.X86_64.v12 t = q.v12 ∧ GsProposal.X86_64.v13 t = q.v13 ∧ GsProposal.X86_64.index t = word q.index := by
  obtain ⟨_,_,_,_,cfg,idx,_,mem⟩ := h
  have st := spillStable b s q
  obtain ⟨a,d⟩ := e.data.2.2.2 side
  have v := reads e _ st 1160 (by have := e.valid.config; omega)
  have w := reads e _ st 1208 e.valid.config
  change GsProposal.X86_64.config t = _ at cfg
  change GsProposal.X86_64.input t = _ at idx
  unfold GsProposal.X86_64.v12 GsProposal.X86_64.v13 GsProposal.X86_64.index
  rw [cfg,idx,mem]
  refine ⟨?_,?_,indexValue e _ st⟩
  · rw [BitVec.add_assoc] at a ⊢
    exact v.trans a
  · rw [BitVec.add_assoc] at d ⊢
    exact w.trans d

def Encoded (b : Word) (s t : Cpu) (q : Request) :=
  Fixed s t ∧ t.regs.rsp = frame s ∧ t.rip = b+56 ∧ t.mem = encoded b s q

theorem encoder (e : Boundary r b s q) (side : q.proposals = 0) (f : Fixed s t)
    (h : SelectArgs b s t q) :
    ∃ u, GsProposal.X86_64.Run (b-880) t u ∧ Encoded b s u q := by
  have entry := e.select side t h
  obtain ⟨a,d,i⟩ := inputWords e side h
  obtain ⟨u,run,_,mem,_⟩ := (show GsProposal.X86_64.ReferenceClaim from GsProposal.X86_64.equal.reference) _ _ entry
  obtain ⟨v,run',pc,sp,live,regs⟩ := (show GsProposal.X86_64.ABIClaim from GsProposal.X86_64.equal.abi) _ _ entry
  cases selectorUnique run run'
  obtain ⟨z,run'',_,_,am,_⟩ := (show GsProposal.X86_64.DisclosureClaim from GsProposal.X86_64.equal.disclosure) _ _ entry
  cases selectorUnique run run''
  obtain ⟨_,_,stack,lr,_,_,src',m⟩ := h
  change GsProposal.X86_64.output t = _ at src'
  unfold GsProposal.X86_64.referenceMemory GsProposal.X86_64.result GsProposal.X86_64.chosen at mem
  rw [a,d,i,src',m] at mem
  rw [stack,slot,BitVec.sub_add_cancel] at sp
  refine ⟨u,run,⟨live,?_⟩,sp,pc.trans lr,mem⟩
  simp only [VarintLength.X86_64.ambient, Prod.mk.injEq] at am
  obtain ⟨fs,gs,x,y,mx⟩ := am
  have r1 := regs .rbx (by simp)
  have r2 := regs .rbp (by simp)
  have r3 := regs .r12 (by simp)
  have r4 := regs .r13 (by simp)
  have r5 := regs .r14 (by simp)
  have r6 := regs .r15 (by simp)
  simp [Regs.get] at r1 r2 r3 r4 r5 r6
  simpa only [Kept,r1,r2,r3,r4,r5,r6,fs,gs,x,y,mx] using f.2

end Libp2p.StreamPropose.X86_64
