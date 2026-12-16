import Proofs.StreamMsOutARM64Packed
namespace Libp2p.StreamMsOut.ARM64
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


def Encoded (b : Word) (s t : State) (q : Request) :=
  Fixed s t ∧ t.pc = b+40 ∧ t.readReg64 .x29 = frame s ∧ t.mem = encoded s q

theorem encoder (e : CallBoundary b s q) (f : Fixed s t)
    (fp : t.readReg64 .x29 = frame s) (h : EncodeArgs b s t q) :
    ∃ u, MsPut.ARM64.Run (b-10064) t u q.slice ∧ Encoded b s u q := by
  have entry := e.encode t h
  obtain ⟨l,pc,_,mem,_,events⟩ := MsPut.ARM64.call_execution entry
  have abi := MsPut.ARM64.abi_roll t (MsPut.ARM64.callSites q.slice)
  obtain ⟨_,_,_,lr,_,_,source,m,_⟩ := h
  have sp := congrArg (fun t => t.sp) abi.1
  have live := congrArg (fun t => t.status) abi.1
  unfold MsPut.ARM64.expected at mem
  change t.readReg64 .x2 = _ at source
  rw [source,m] at mem
  refine ⟨MsPut.ARM64.roll t (MsPut.ARM64.callSites q.slice),?_,⟨live.trans f.1,sp.trans f.2.1,abi.1.trans f.2.2.1,?_⟩,pc.trans lr,
    (abi.2 29 (by decide)).trans fp,mem⟩
  · rw [MsPut.ARM64.Run,←events]; exact l.observed
  · intro i hi u v
    apply Eq.trans _ (f.2.2.2 i hi u v)
    apply abi.2
    simp [smallReg (j:=0#5) hi (by decide),
      smallReg (j:=1#5) hi (by decide),
      smallReg (j:=2#5) hi (by decide),
      smallReg (j:=3#5) hi (by decide),
      smallReg (j:=4#5) hi (by decide),
      smallReg (j:=5#5) hi (by decide),
      smallReg (j:=6#5) hi (by decide)]

theorem encoderUnique {x y : State} {xs : List MsPut.ARM64.Observation}
    (run : MsPut.ARM64.ObservedRun b s xs x) (other : MsPut.ARM64.ObservedRun b s xs y) :
    x = y := by
  induction run generalizing y with
  | done => cases other; rfl
  | next one tail ih =>
    cases other with
    | next two rest =>
      apply ih
      have same : ∀ {s u v o p}, MsPut.ARM64.ObservedStep b s o u →
          MsPut.ARM64.ObservedStep b s p v → u = v := by
        intro s u v o p m n
        cases m with
        | retire i _ fi _ =>
          cases n with
          | retire j _ fj _ =>
            rw [Option.some.inj (fi.symm.trans fj)]
      rw [same one two]
      exact rest

end Libp2p.StreamMsOut.ARM64
