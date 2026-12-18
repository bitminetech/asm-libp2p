import Proofs.QOpenedReadSlot
import Proofs.StreamNewX86_64Equal
import Proofs.HeapAllocX86_64Memory
import Proofs.QOpenedX86_64PathCreate
import Proofs.QOpenedX86_64PathMade
import Proofs.HeapAllocX86_64Memory
import Proofs.QOpenedX86_64Resolve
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


theorem slotRead (e : Boundary r b s q) (ok : decision q = .create) :
    read (createStream b s (resolved b s q) q.create) (frame s+64) = allocated q := by
  unfold createStream StreamNew.X86_64.result
  apply readSlot write read (e.valid.create ok) (ptr s) (frame s+64) _
    (fun m => stored m _)
  intro m x j _ hj
  have step : Stable (Region (ptr s) q.create.extent) m (write m (ptr s+word j) x) :=
    wrote (self _ _) (fun _ h => sub j hj h)
  rw [(e.valid.inboundRequest ok).1] at step
  exact step.read (fun _ h u => e.stackApart _ (.inl (sub 64 (by decide) h)) u)

theorem allocate (e : Boundary r b s q) (ok : decision q = .create)
    (d : Live s t (b+282)) (mem : t.mem = resolved b s q)
    (p : arg t = ptr s) (wire : t.regs.r8 = q.wire) :
    ∃ u w v, Part r b s q createPath t u ∧ Piece r b s q u w .create ∧
      Part r b s q madePath w v ∧
      Live s v (if allocated q = 0 then (b+326) else (b+324)) ∧
      v.mem = createStream b s (resolved b s q) q.create ∧ v.regs.r8 = allocated q ∧
      Stable (Rest s q) (spilled s) (createStream b s (resolved b s q) q.create) := by
  obtain ⟨u,part,pc,running,sp,held,memory,p0,p1,p2⟩ := stepCreate e d mem (resolvedSafe b s q) p wire
  have back : ret u = (b+314) := by
    unfold ret
    rw [sp,memory]
    exact stored _ _ _
  have args : createArgs b s u q := ⟨⟨pc,running,sp,back,p0,p1,memory,held.2.2.2.2.2.2.2.2.2.1⟩,p2⟩
  have en := e.createEntry ok u args
  obtain ⟨w,run,abi,_,mw,foot⟩ := StreamNew.X86_64.verified en
  have site := args.1
  have live : Live s w (b+314) := by
    obtain ⟨fixed,pc,sp,run⟩ := abi
    change w.rip = ret u at pc
    exact ⟨pc.trans site.ret,run,by rw [sp,site.sp,link,BitVec.sub_add_cancel],keepChain held fixed⟩
  have result : w.mem = createStream b s (resolved b s q) q.create := by
    rw [mw,createStream,(e.valid.inboundRequest ok).2.2.1]
    let v := invoke s (b+314) (ptr s) (frame s+88) (frame s+64) (createMem s (resolved b s q) q.wire)
    have m : u.mem = v.mem := site.mem
    have p : arg u = arg v := site.state
    have key : ptr u = ptr v := site.input
    have st : u.regs.rsp = v.regs.rsp := site.sp
    have dest : out u = out v := p2
    change StreamNew.X86_64.result (b-49520) u q.create = StreamNew.X86_64.result (b-49520) v q.create
    simp only [arg,ptr,out] at p key dest
    simp only [StreamNew.X86_64.result, StreamNew.X86_64.prepared, StreamNew.X86_64.fields, StreamNew.X86_64.saved, StreamNew.X86_64.link, StreamNew.X86_64.pair, StreamNew.X86_64.frame, StreamNew.X86_64.out, StreamNew.X86_64.ptr, StreamNew.X86_64.arg, m, p, key, st, dest]
  have change : Stable (StreamNew.X86_64.owned u q.create) u.mem w.mem := foot
  rw [site.mem,result] at change
  have stable : Stable (Rest s q) (spilled s) (createStream b s (resolved b s q) q.create) := by
    apply chain (linkRest (packet (packet (resolvedSafe b s q) q.wire 40 (by decide)) 0 48 (by decide)) (b+314))
    apply weaken change
    intro x hx
    rcases e.createSpace ok u args x hx with h|h
    · exact .inr (.inr h)
    · have eq : frame s+64 = frame s+56+word 8 := by unfold word; bv_omega
      rw [eq] at h
      exact .inl (sub 8 (by decide) h)
  obtain ⟨v,part2,d,m,h⟩ := stepMade e live result stable (slotRead e ok)
  exact ⟨u,w,v,part,⟨args,en,run⟩,part2,d,m,h,stable⟩

end Libp2p.QOpened.X86_64
