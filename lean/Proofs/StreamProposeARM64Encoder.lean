import Requirements.StreamProposeARM64Equal
import Proofs.StreamProposeARM64Select
namespace Libp2p.StreamPropose.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}
open StreamQueue (Bytes Clear)
open StreamQueue.ARM64 (self weaken keep wordStable byteStable)


theorem retireUnique {xs ys} (h : GsProposal.ARM64.Retires (GsProposal.ARM64.program b) xs s t)
    (g : GsProposal.ARM64.Retires (GsProposal.ARM64.program b) ys s u) (len : xs.length = ys.length) : t = u := by
  induction h generalizing u ys with
  | done => cases g <;> simp_all
  | next p _ ih =>
    cases g with
    | done => simp at len
    | next p' g' =>
      cases p with
      | exec _ fi _ _ =>
        cases p' with
        | exec _ fj _ _ =>
          rw [Option.some.inj (fj.symm.trans fi)] at g'
          exact ih g' (Nat.succ.inj len)

theorem selectorUnique (h : GsProposal.ARM64.Run b s t) (g : GsProposal.ARM64.Run b s u) : t = u :=
  retireUnique h g rfl

theorem inputWords (e : CallBoundary b s q) (side : q.proposals = 0) (h : SelectArgs b s t q) :
    GsProposal.ARM64.v12 t = q.v12 ∧ GsProposal.ARM64.v13 t = q.v13 ∧ GsProposal.ARM64.index t = word q.index := by
  obtain ⟨_,_,_,_,cfg,idx,_,mem⟩ := h
  have st := spillStable b s q
  obtain ⟨a,d⟩ := e.data.2.2.2 side
  have v := reads e _ st 1160 (by have := e.valid.config; omega)
  have w := reads e _ st 1208 e.valid.config
  change GsProposal.ARM64.config t = _ at cfg
  change GsProposal.ARM64.input t = _ at idx
  unfold GsProposal.ARM64.v12 GsProposal.ARM64.v13 GsProposal.ARM64.index
  rw [cfg,idx,mem]
  refine ⟨?_,?_,indexValue e _ st⟩
  · rw [BitVec.add_assoc] at a ⊢
    exact v.trans a
  · rw [BitVec.add_assoc] at d ⊢
    exact w.trans d

def Encoded (b : Word) (s t : State) (q : Request) :=
  Fixed s t ∧ t.pc = b+44 ∧ t.readReg64 .x29 = frame s ∧ t.mem = encoded b s q

theorem encoder (e : CallBoundary b s q) (side : q.proposals = 0) (f : Fixed s t)
    (fp : t.readReg64 .x29 = frame s) (h : SelectArgs b s t q) :
    ∃ u, GsProposal.ARM64.Run (b+928) t u ∧ Encoded b s u q := by
  have entry := e.select side t h
  obtain ⟨a,d,i⟩ := inputWords e side h
  obtain ⟨u,run,_,mem,_⟩ := (show GsProposal.ARM64.ReferenceClaim from GsProposal.ARM64.equal.reference) _ _ entry
  obtain ⟨v,run',pc,sp,live,regs⟩ := (show GsProposal.ARM64.ABIClaim from GsProposal.ARM64.equal.abi) _ _ entry
  cases selectorUnique run run'
  obtain ⟨z,run'',_,_,am⟩ := (show GsProposal.ARM64.DisclosureClaim from GsProposal.ARM64.equal.disclosure) _ _ entry
  cases selectorUnique run run''
  obtain ⟨_,_,stack,lr,_,_,src',m⟩ := h
  change GsProposal.ARM64.output t = _ at src'
  unfold GsProposal.ARM64.referenceMemory GsProposal.ARM64.result GsProposal.ARM64.chosen at mem
  rw [a,d,i,src',m] at mem
  refine ⟨u,run,⟨live.trans f.1,sp.trans stack,am.trans f.2.2.1,?_⟩,pc.trans lr,
    (regs 29 (by decide)).trans fp,mem⟩
  intro i hi h29 h30
  apply Eq.trans _ (f.2.2.2 i hi h29 h30)
  apply regs
  simp [smallReg (j:=0#5) hi (by decide),smallReg (j:=9#5) hi (by decide),
    smallReg (j:=10#5) hi (by decide),smallReg (j:=11#5) hi (by decide),smallReg (j:=12#5) hi (by decide)]

end Libp2p.StreamPropose.ARM64
