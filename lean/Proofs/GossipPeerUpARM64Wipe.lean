import Proofs.ZeroARM64Equal
import Proofs.GossipPeerUpARM64Reads
namespace Libp2p.GossipPeerUp.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)



theorem jobAtCall (_e : CallBoundary b s q) (args : wipeArgs b s u q) :
    Zero.ARM64.descriptor u = zeroJob q := by
  have p : u.readReg64 .x0 = frame s+56 := args.state
  unfold Zero.ARM64.descriptor
  rw [args.mem,p,BitVec.add_assoc,BitVec.add_assoc]
  exact (fun {a b c x y z : Word} (h : a=x) (g : b=y) (f : c=z) =>
    show Zero.WordJob.mk a b c = Zero.WordJob.mk x y z by rw [h,g,f]) (slot8 b s q) (slot16 b s q) (slot24 b s q)

theorem wipeReturn (e : CallBoundary b s q) (args : wipeArgs b s u q)
    (held : Live s u (b-55696)) :
    ∃ t, Piece b s q u t .wipe ∧ Live s t (b+112) ∧ t.mem = cleared b s q := by
  have en := e.wipeEntry u args

  obtain ⟨t,run,pc,memory,status,_⟩ :=
    Zero.ARM64.call en.image en.live en.pc en.descriptorRead en.stateWrite
  obtain ⟨env,keep⟩ := run.preserves
  have rest : ambient t = ambient u := by
    have eq (x : State) (h : x.status = .Running) : Zero.ARM64.Rest x = ambient x := by
      unfold Zero.ARM64.Rest
      rw [show x.setStatus .Running = x by rw [← h]; rfl]
    rw [eq t (status.trans en.live),eq u en.live] at env
    exact env
  refine ⟨t,⟨args,en,run.events⟩,⟨pc.trans args.ret,status.trans en.live,
    (congrArg State.sp rest).trans held.sp,(keep 29 (by decide)).trans held.fp,
    rest.trans held.env,fun j hj x y w => (keep j (by omega)).trans (held.regs j hj x y w)⟩,?_⟩
  have input : u.readReg64 .x1 = ptr s+ring q := args.input
  rw [memory]
  unfold Zero.ARM64.outputMemory
  rw [jobAtCall e args,input,args.mem]
  simp only [zeroGood,if_true]
  simp [zeroJob,bytesLimit e.valid,BitVec.add_zero,
    BitVec.zero_and,decide_true,Nat.mul_comm 8 (bytes q / 8),alignedSize,Nat.sub_self]
  rfl

end Libp2p.GossipPeerUp.ARM64
