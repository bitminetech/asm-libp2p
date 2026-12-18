import Proofs.HeapAllocX86_64Memory
import Proofs.QOpenedX86_64LookupMemory
namespace Libp2p.QOpened.X86_64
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

theorem lookedSafe (b : Word) (s : Cpu) (q : Request) :
    Stable (Rest s q) (spilled s) (looked b s q) := by
  apply chain (packet (savedSafe s q) q.tag 16 (by decide))
  apply weaken (lookupStable b s q)
  rintro x (h|h|h)
  · left
    apply sub (n:=8) 8 (by decide)
    simpa [word,BitVec.add_assoc] using h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inr (.inr h)))

theorem afterSearch (b : Word) (s : Cpu) (q : Request) :
    Stable (early s) s.mem (looked b s q) := by
  apply chain (starting s q)
  apply weaken (lookupStable b s q)
  rintro x (h|h|h)
  · exact .inl (.inl (sub 64 (by decide) h))
  · exact .inl (.inr h)
  · exact .inr h

local instance lookupPlace : Stream.X86_64.Placement := streamPlacement

theorem peerAgreement (b : Word) (u v : Cpu) (g : Stream.Geometry)
    (mem : u.mem = v.mem) (stack : u.regs.rsp = v.regs.rsp) (p : u.regs.rdi = v.regs.rdi) (key : u.regs.rsi = v.regs.rsi) (dest : u.regs.rdx = v.regs.rdx) :
    Stream.X86_64.returnMemory b u g = Stream.X86_64.returnMemory b v g := by
  simp only [Stream.X86_64.returnMemory,Stream.X86_64.spent,Stream.X86_64.spillSlot,Stream.X86_64.slot,Stream.X86_64.saved,Stream.X86_64.privateStack,Stream.X86_64.result,List.take_succ_cons,List.take_zero,List.foldl_cons,List.foldl_nil,mem,stack,p,key,dest]

end Libp2p.QOpened.X86_64
