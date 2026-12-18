import Proofs.ShellFlushARM64MacOSShift
namespace Libp2p.ShellFlush.ARM64.MacOS
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


variable {τ : Word} {q : ShellConnEvent.Request} {l : ShellDrop.Lease}


open ShellConnEvent
variable {x d err : Word} {res : Result} {old : Memory}

theorem countStep (e : Boundary τ b s q l) (safe : Stable (owned τ s q) s.mem m)
    (st : StateAt b s 188 m v) (c : cursor s x d err v) :
    ∃ u, Single b v (countTrace b s) u ∧
      StateAt b s 192 (store m (context s+24) d) u ∧ cursor s x d err u := by
  obtain ⟨ip,live,stk,held,mem⟩ := st
  obtain ⟨ct,ev,nv,dv,errReg⟩ := c
  have im := loaded e safe
  have write := e.write
  rw [← safe.2.2.1] at write
  simp at write
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec ct ev nv dv errReg
  apply execute (xs:=countPath)
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    countPath,countTrace,ip,live,stk,mem,
    ct,ev,nv,dv,errReg,write,
    im,tp,vec]
  exact ⟨reg,vec⟩

theorem Header.change (e : Boundary τ b s q l) (h : Header s q l m q.count) (d : Word) :
    Header s q l (store m (context s+24) d) q.count := by
  have stable : Stable (Contains (context s+24) 8) m (store m (context s+24) d) := by
    unfold store
    exact (reflStable _ _).word (v:=d) (fun _ x => x)
  apply Header.keep e h stable
  intro p hit
  constructor
  · obtain ⟨⟨j,hj⟩,rfl⟩ := hit
    rintro ⟨⟨k,hk⟩,eq⟩
    change context s + word 24 + word j = context s + word k at eq
    simp only [word,BitVec.add_assoc,BitVec.add_right_inj,← BitVec.ofNat_add] at eq
    have he := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_ofNat] at he
    omega
  · intro a
    apply e.distinct p (slice (k:=24) (n:=8) (by omega) hit)
    apply slice (k:=0) (n:=24) (by have := headerSize e;omega)
    simpa [word] using a

def arrived (τ : Word) (s : State) (q : Request) (res : Result) (t : State) :=
  Preserved s t ∧ Output τ s q res t ∧ Unchanged τ s q t

theorem endResult {w : Memory} (status : res.status = 0)
    (moved : res.sent ≠ 0 → res.error = 0 → Shifted τ s res.sent w)
    (computed : old = finish store (fun _ _ => w) (context s) (events s) q (used s) res s.mem) :
    Done τ s q (arrived τ s q res) old := by
  intro t abi value h
  refine ⟨abi,⟨value.trans status.symm,w,moved,?_⟩,h.stable⟩
  rw [computed] at h
  exact h.same

end Libp2p.ShellFlush.ARM64.MacOS
