import Proofs.RpcMsgARM64InvalidABI

namespace Libp2p.RpcMsg.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}


theorem penalize (e : Boundary c s) (env : InvalidEnvironment c s)
    (i : Nat) (hi : i < c.a.q.entries.length) (h : Held c s t) (site : InvalidSite c t)
    (data : ScoreInvalid.Inputs t.mem.read64 c.a.state (c.frame+96) (score c.a.q i)) :
    ∃ u es, InvalidRun c i t u es ∧ At c s u (c.base+520) ∧
      u.mem = ScoreInvalid.reference .arm64 Arm64.Memory.write64 c.a.state (score c.a.q i) t.mem := by
  have entry := env i hi (scoreValid e.geometry hi) t h.frame h.live site data
  have edit := scoreCell e.geometry hi
  obtain ⟨u,run,abi,_,post,flags,_⟩ := ScoreInvalid.ARM64.verified entry
  have raw : u.mem = ScoreInvalid.reference .arm64 poke c.a.state (score c.a.q i) t.mem := by
    rw [post,ScoreInvalid.ARM64.result,ScoreInvalid.ARM64.ptr,HeapFree.ARM64.ptr,site.state];rfl
  have frame : Same c s u.mem := by
    rw [raw,ScoreInvalid.reference]
    split
    · exact Same.writeAt e h.frame (.inr edit) _
    · exact h.frame
  have mem : u.mem = ScoreInvalid.reference .arm64 Arm64.Memory.write64 c.a.state (score c.a.q i) t.mem := by
    rw [raw]
    unfold ScoreInvalid.reference
    split <;> rfl
  have beyond : Beyond c t.mem u.mem := by
    rw [mem,ScoreInvalid.reference]
    split
    · exact fun x no => Except.store _ _ _ x (fun hx => no (.inr (edit _ hx)))
    · exact fun _ _ => rfl
  have saved := Slots.keep e h.saved beyond

  have ctrl := (returnedControl entry run abi).trans h.keep.1
  refine ⟨u,_,⟨entry,site,run,rfl⟩,?_,mem⟩
  unfold ScoreInvalid.ARM64.ABI at abi
  split at abi
  · obtain ⟨pc,sp,live,w,ready,regs,vec⟩ := abi
    obtain ⟨_,_,_,_,_,_,_,amb,gr⟩ := ready
    have vectors : w.vregs = t.vregs := by exact (congrArg State.vregs amb : (ambient w).vregs = (ambient t).vregs)
    refine ⟨⟨live.trans h.live,frame,⟨ctrl,?_,?_⟩,saved⟩,pc.trans site.link,sp.trans site.stack⟩
    · intro j lo hi
      have g := regs j (by intro eq;subst j;revert lo;decide) (by intro eq;subst j;revert lo;decide)
      exact g.trans ((gr j (by omega)).trans (h.keep.2.1 j lo hi))
    · intro j a b
      exact (vec j a b).trans (by simpa only [State.readVReg128,vectors] using h.keep.2.2 j a b)
  · obtain ⟨pc,amb,regs⟩ := abi
    have live : u.status = t.status := by exact (congrArg State.status amb : (ambient u).status = (ambient t).status)
    have sp : u.sp = t.sp := by exact (congrArg State.sp amb : (ambient u).sp = (ambient t).sp)
    have vectors : u.vregs = t.vregs := by exact (congrArg State.vregs amb : (ambient u).vregs = (ambient t).vregs)
    refine ⟨⟨live.trans h.live,frame,⟨ctrl,?_,?_⟩,saved⟩,pc.trans site.link,sp.trans site.stack⟩
    · exact fun j lo hi => (regs j (by omega)).trans (h.keep.2.1 j lo hi)
    · intro j a b
      simpa only [State.readVReg128,vectors] using h.keep.2.2 j a b

end Libp2p.RpcMsg.ARM64
