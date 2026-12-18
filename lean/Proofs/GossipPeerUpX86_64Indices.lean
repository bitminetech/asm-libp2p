import Proofs.GossipPeerUpX86_64Attempt
import Proofs.DwRingX86_64Equal
import Proofs.StreamIndexX86_64Equal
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



theorem lookupReturn (e : Boundary r b s q) (args : lookupArgs b s u q)
    (held : Kept s u) :
    ∃ t, Piece r b s q u t .lookup ∧ Live s t (b+80) ∧ t.mem = located b s q := by
  have en := e.lookupEntry u args
  obtain ⟨t,steps,run,_,pc,sp,status,memory,keep,env,_⟩ := DwRing.X86_64.executes _ _ en
  have site := args.1
  have live : Live s t (b+80) := by
    have fixed : Kept u t := by
      refine ⟨keep .rbx (by simp),keep .rbp (by simp),keep .r12 (by simp),
        keep .r13 (by simp),keep .r14 (by simp),keep .r15 (by simp),?_⟩
      simpa only [VarintLength.X86_64.ambient,Prod.mk.injEq] using env
    exact ⟨pc.trans site.ret,status,by rw [sp,site.sp,link,BitVec.sub_add_cancel],keepChain held fixed⟩
  refine ⟨t,⟨args,en,run,steps⟩,live,?_⟩
  have table : DwRing.X86_64.tableStart u = word q.rings := by
    change read u.mem (ptr u+1480) = _
    rw [site.mem,site.state]
    exact lookupTable e
  have key : DwRing.X86_64.peerIndex u = word q.index := by
    change read u.mem (arg u) = _
    rw [site.mem,site.input]
    exact lookupKey e
  have slots : DwRing.X86_64.ringSlots u = word q.width := by
    change read u.mem (ptr u+1176) = _
    rw [site.mem,site.state]
    exact e.resetFields
  have value : DwRing.X86_64.resultOffset u = ring q := by
    unfold DwRing.X86_64.resultOffset
    rw [table,slots,key]
    exact encodeRing q
  rw [memory]
  change write u.mem (out u) (DwRing.X86_64.resultOffset u) = _
  rw [site.mem,args.2,value]
  rfl

theorem resolveReturn (e : Boundary r b s q) (nz : opened q ≠ 0) (args : resolveArgs b s u q)
    (held : Kept s u) :
    ∃ t, Piece r b s q u t .resolve ∧ Live s t (b+292) ∧ t.mem = resolved b s q := by
  have en := e.resolveEntry nz u args
  obtain ⟨t,steps,run,_,pc,sp,status,memory,keep,env,_⟩ := StreamIndex.X86_64.executes _ _ en
  have site := args.1
  have live : Live s t (b+292) := by
    have fixed : Kept u t := by
      refine ⟨keep .rbx (by simp),keep .rbp (by simp),keep .r12 (by simp),
        keep .r13 (by simp),keep .r14 (by simp),keep .r15 (by simp),?_⟩
      simpa only [VarintLength.X86_64.ambient,Prod.mk.injEq] using env
    exact ⟨pc.trans site.ret,status,by rw [sp,site.sp,link,BitVec.sub_add_cancel],keepChain held fixed⟩
  refine ⟨t,⟨args,en,run,steps⟩,live,?_⟩
  have table : StreamIndex.X86_64.tableStart u = word q.stream.table.streams.offset := by
    change read u.mem (ptr u+1312) = _
    rw [site.mem,site.state]
    exact e.streamTable nz
  have key : StreamIndex.X86_64.inputOffset u = opened q := by
    change read u.mem (arg u) = _
    rw [site.mem,site.input]
    refine (readLink e 104 (by decide) _).trans ?_
    exact openingValue b s q
  have value : StreamIndex.X86_64.resultIndex u = indexOf q := by
    unfold StreamIndex.X86_64.resultIndex
    rw [table,key,indexBase e.valid]
    rfl
  rw [memory]
  change write u.mem (out u) (StreamIndex.X86_64.resultIndex u) = _
  rw [site.mem,args.2,value]
  rfl

end Libp2p.GossipPeerUp.X86_64
