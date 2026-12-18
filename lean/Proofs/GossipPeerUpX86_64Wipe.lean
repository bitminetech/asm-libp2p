import Proofs.ZeroX86_64Equal
import Proofs.HeapAllocX86_64Memory
import Proofs.GossipPeerUpX86_64Reads
namespace Libp2p.GossipPeerUp.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)



theorem jobAtCall (e : Boundary r b s q) (args : wipeArgs b s u q) :
    Zero.X86_64.descriptor u = zeroJob q := by
  have p : u.regs.rdi = frame s+72 := args.state
  unfold Zero.X86_64.descriptor
  rw [args.mem,p,BitVec.add_assoc,BitVec.add_assoc]
  exact (fun {a b c x y z : Word} (h : a=x) (g : b=y) (f : c=z) =>
    show Zero.WordJob.mk a b c = Zero.WordJob.mk x y z by rw [h,g,f]) (slot8 e) (slot16 e) (slot24 e)

theorem wipeReturn (e : Boundary r b s q) (args : wipeArgs b s u q)
    (held : Kept s u) :
    ∃ t, Piece r b s q u t .wipe ∧ Live s t (b+143) ∧ t.mem = cleared b s q := by
  have en := e.wipeEntry u args

  obtain ⟨t,run,_,pc,memory,status,sp,_⟩ := Zero.X86_64.call
    en.imageLoaded en.live en.pc en.codePC en.canReturn en.codeSeparate
    (fun good _ hi _ hk => Zero.X86_64.disjointStack en good hi hk)
  obtain ⟨events,observed⟩ := run.observe pc en.returnOutside
  have serial : Zero.X86_64.Serial (b-56992) u t := by
    unfold Zero.X86_64.Serial Zero.X86_64.trace
    rw [← observed.events]
    exact observed
  have fixed : Kept u t := by
    obtain ⟨a,b,c,d,f,g,_⟩ := run.saves
    refine ⟨a,b,c,d,f,g,?_⟩
    simpa only [VarintLength.X86_64.ambient,Prod.mk.injEq] using run.ambient
  refine ⟨t,⟨args,en,serial⟩,⟨pc.trans args.ret,status,by rw [sp,args.sp,link]; bv_omega,
    keepChain held fixed⟩,?_⟩
  have input : u.regs.rsi = ptr s+ring q := args.input
  rw [memory]
  unfold Zero.X86_64.outputMemory Zero.X86_64.destination
  rw [jobAtCall e args,input,args.mem]
  simp only [zeroGood,if_true]
  simp [Zero.X86_64.payload,zeroJob,bytesLimit e.valid,BitVec.add_zero,
    BitVec.zero_and,decide_true,Nat.mul_comm 8 (bytes q / 8),alignedSize,Nat.sub_self]
  rfl

end Libp2p.GossipPeerUp.X86_64
