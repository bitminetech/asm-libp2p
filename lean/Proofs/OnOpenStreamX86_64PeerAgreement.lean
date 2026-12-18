import Proofs.HeapAllocX86_64Memory
import Proofs.OnOpenStreamX86_64BeforeAlloc
namespace Libp2p.OnOpenStream.X86_64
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

local instance lookupPlace : Peer.X86_64.Placement := peerPlacement

theorem peerAgreement (b : Word) (u v : Cpu) (g : Peer.Geometry)
    (mem : u.mem = v.mem) (stack : u.regs.rsp = v.regs.rsp) (p : u.regs.rdi = v.regs.rdi) (key : u.regs.rsi = v.regs.rsi) (dest : u.regs.rdx = v.regs.rdx) :
    Peer.X86_64.returnMemory b u g = Peer.X86_64.returnMemory b v g := by
  simp only [Peer.X86_64.returnMemory,Peer.X86_64.leafMemory,Peer.X86_64.spent,Peer.X86_64.spillSlot,Peer.X86_64.slot,Peer.X86_64.saved,Peer.X86_64.privateStack,Peer.X86_64.rawResult,Peer.X86_64.result,List.take_succ_cons,List.take_zero,List.foldl_cons,List.foldl_nil,mem,stack,p,key,dest]

end Libp2p.OnOpenStream.X86_64
