import Proofs.QuicConfigARM64Block0
import Proofs.QuicConfigARM64Block4
import Proofs.QuicConfigARM64Block8
import Proofs.QuicConfigARM64Block12
import Proofs.QuicConfigARM64Block16
import Proofs.QuicConfigARM64Block19
import Proofs.QuicConfigARM64Block20
import Proofs.QuicConfigARM64Block21
import Proofs.QuicConfigARM64Block22
import Proofs.QuicConfigARM64Block23
namespace Libp2p.QuicConfig.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

theorem finish (e : CallBoundary b s q) (r : Ready b s t q 184 24) :
    ∃ u, Segment b t [(b+184,[]),(b+188,[])] u ∧ Preserved s u ∧ ptr u = 0#64 ∧ u.mem = stage s q 24 := by
  have im := loaded e (stable s q 24 (by decide))
  let xs : List (Fin 48) := [46,47]
  have loc : Located b t xs ∧ trace b t xs = [(b+184,[]),(b+188,[])] := by
    simp [xs,trace,Located,roll,scalar,r64,address,accesses,instructions,
      PeerRelease.ARM64.accesses,State.setPC,State.writeReg64,allowed,r.pcEq,word,r.running,r.mem,im]
  obtain ⟨ok,tr⟩ := loc
  have run := ok.run
  rw [tr] at run
  refine ⟨_,run,⟨?_,r.ctx,?_⟩,rfl,r.mem⟩
  · simp [xs,roll,scalar,r64,Reg.lr,State.setPC,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,r.regs 30#5 (by decide)]
  intro i hi
  have h : i ≠ 0#5 := by intro eq;subst i;contradiction
  have g : i ≠ 3#5 := by intro eq;subst i;contradiction
  simp [xs,roll,scalar,State.setPC,State.writeReg64,RegFile.write,State.readReg64,RegFile.read,h,r.regs i g]

theorem check (e : CallBoundary b s q) :
    ∃ u, Run b s u q ∧ Preserved s u ∧ ptr u = 0#64 ∧ u.mem = stage s q 24 := by
  have h0 := start e
  obtain ⟨_,r0,h4⟩ := group0 e h0
  obtain ⟨_,r4,h8⟩ := group4 e h4
  obtain ⟨_,r8,h12⟩ := group8 e h8
  obtain ⟨_,r12,h16⟩ := group12 e h12
  obtain ⟨_,r16,h19⟩ := group16 e h16
  obtain ⟨_,r19,h20⟩ := group19 e h19
  obtain ⟨_,r20,h21⟩ := group20 e h20
  obtain ⟨_,r21,h22⟩ := group21 e h21
  obtain ⟨_,r22,h23⟩ := group22 e h22
  obtain ⟨_,r23,h24⟩ := group23 e h23
  obtain ⟨_,ret,p⟩ := finish e h24
  exact ⟨_,r0.append (r4.append (r8.append (r12.append (r16.append (r19.append (r20.append (r21.append (r22.append (r23.append ret))))))))),p⟩

end Libp2p.QuicConfig.ARM64
