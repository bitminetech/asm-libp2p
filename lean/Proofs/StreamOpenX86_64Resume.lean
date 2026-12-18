import Proofs.HeapAllocX86_64Memory
import Proofs.StreamOpenX86_64Ranges
namespace Libp2p.StreamOpen.X86_64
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



theorem keepChain (h : Kept s t) (g : Kept t u) : Kept s u := by
  unfold Kept at *
  grind

theorem linkRest (h : Stable (Rest s q) (saved s) m) (v : Val) :
    Stable (Rest s q) (saved s) (write m (link s) v) :=
  wrote h (fun _ g => .inr (.inl g))

theorem afterAlloc (e : Boundary r b s q) (args : allocArgs b s u q)
    (held : Kept s u) (st : Stable (Rest s q) (saved s) (allocMem b s q)) :
    ∃ t, Piece r b s q u t .alloc ∧ Live s t (b+125) ∧ Stable (Rest s q) (saved s) t.mem ∧
      t.regs.rax = 0 ∧ t.mem = (allocated b s q) ∧ StreamNew.Outcome (create q) := by
  obtain ⟨t,piece,abi,foot,ok,mem,correctness⟩ := callAlloc e args
  have site := args.1
  have space := e.allocSpace u args
  have change : Stable (StreamNew.X86_64.owned u (create q)) u.mem t.mem := foot
  have live : Live s t (b+125) := by
    obtain ⟨fixed,pc,sp,run⟩ := abi
    change t.rip = ret u at pc
    exact ⟨pc.trans site.ret,run,by rw [sp,site.sp,link,BitVec.sub_add_cancel],keepChain held fixed⟩
  rw [site.mem] at change
  have safe : Stable (Rest s q) (write (allocMem b s q) (link s) (b+125)) t.mem := by
    apply weaken change
    intro x hx
    rcases space x hx with h|h
    · exact .inr (.inr h)
    · have eq : frame s+88 = frame s+64+word 24 := by unfold word; bv_omega
      rw [eq] at h
      exact .inl (sub 24 (by decide) h)
  exact ⟨t,piece,live,chain (linkRest st _) safe,ok,mem,correctness⟩

theorem afterGreet (e : Boundary r b s q) (test : slot q ≠ 0) (args : greetArgs b s u q)
    (held : Kept s u) (st : Stable (Rest s q) (saved s) (greetMem b s q)) :
    ∃ t, Piece r b s q u t .greet ∧ Live s t (b+238) ∧ Stable (Rest s q) (saved s) t.mem ∧
      t.regs.rax = StreamMsOut.status (hello q) ∧ t.mem = (offerMem b s q) ∧ StreamMsOut.Correct (hello q) ∧ Stable (edits s q) (write (greetMem b s q) (link s) (b+238)) t.mem := by
  obtain ⟨t,piece,abi,foot,ok,mem,correctness⟩ := callGreet e test args
  have site := args.1
  have space := e.greetSpace test u args
  have change : Stable (StreamMsOut.X86_64.owned u (hello q)) u.mem t.mem := foot
  have live : Live s t (b+238) := by
    obtain ⟨fixed,pc,sp,run⟩ := abi
    change t.rip = ret u at pc
    exact ⟨pc.trans site.ret,run,by rw [sp,site.sp,link,BitVec.sub_add_cancel],keepChain held fixed⟩
  rw [site.mem] at change
  have child := weaken change space
  have safe : Stable (Rest s q) (write (greetMem b s q) (link s) (b+238)) t.mem := weaken child (fun _ h => .inr (.inr h))
  exact ⟨t,piece,live,chain (linkRest st _) safe,ok,mem,correctness,child⟩

theorem afterOffer (e : Boundary r b s q) (test : ready q) (args : offerArgs b s u q)
    (held : Kept s u) (st : Stable (Rest s q) (saved s) (offerMem b s q)) :
    ∃ t, Piece r b s q u t .offer ∧ Live s t (b+258) ∧ Stable (Rest s q) (saved s) t.mem ∧
      t.regs.rax = StreamPropose.status q.offer ∧ t.mem = (offered b s q) ∧ StreamPropose.Correct q.offer ∧ Stable (edits s q) (write (offerMem b s q) (link s) (b+258)) t.mem := by
  obtain ⟨t,piece,abi,foot,ok,mem,correctness⟩ := callOffer e test args
  have site := args
  have space := e.offerSpace test u args
  have change : Stable (StreamPropose.X86_64.owned u q.offer) u.mem t.mem := foot
  have live : Live s t (b+258) := by
    obtain ⟨fixed,pc,sp,run⟩ := abi
    change t.rip = ret u at pc
    exact ⟨pc.trans site.ret,run,by rw [sp,site.sp,link,BitVec.sub_add_cancel],keepChain held fixed⟩
  rw [site.mem] at change
  have child := weaken change space
  have safe : Stable (Rest s q) (write (offerMem b s q) (link s) (b+258)) t.mem := weaken child (fun _ h => .inr (.inr h))
  exact ⟨t,piece,live,chain (linkRest st _) safe,ok,mem,correctness,child⟩

theorem afterDispose (e : Boundary r b s q) (test : release q) (args : disposeArgs b s u q)
    (held : Kept s u) (st : Stable (Rest s q) (saved s) (disposeMem b s q)) :
    ∃ t, Piece r b s q u t .dispose ∧ Live s t (b+534) ∧ Stable (Rest s q) (saved s) t.mem ∧
      t.regs.rax = 0 ∧ t.mem = (StreamFree.X86_64.result (b-928) (invoke s (b+534) (frame s+64) 0 (disposeMem b s q)) q.cleanup) := by
  obtain ⟨t,piece,abi,foot,ok,mem⟩ := callDispose e test args
  have site := args
  have space := e.disposeSpace test u args
  have change : Stable (StreamFree.X86_64.owned u q.cleanup) u.mem t.mem := foot
  have live : Live s t (b+534) := by
    obtain ⟨fixed,pc,sp,run⟩ := abi
    change t.rip = ret u at pc
    exact ⟨pc.trans site.ret,run,by rw [sp,site.sp,link,BitVec.sub_add_cancel],keepChain held fixed⟩
  rw [site.mem] at change
  have child := weaken change space
  have safe : Stable (Rest s q) (write (disposeMem b s q) (link s) (b+534)) t.mem := weaken child (fun _ h => .inr (.inr h))
  exact ⟨t,piece,live,chain (linkRest st _) safe,ok,mem⟩

theorem afterDrop (e : Boundary r b s q) (test : slot q = 0) (args : dropArgs b s u q)
    (held : Kept s u) (st : Stable (Rest s q) (saved s) (dropMem b s q)) :
    ∃ t, Piece r b s q u t .drop ∧ Live s t (b+555) ∧ Stable (Rest s q) (saved s) t.mem ∧
      t.regs.rax = 0 ∧ t.mem = (HeapFree.X86_64.result (invoke s (b+555) (arg s+24) 0 (dropMem b s q)) q.unused) ∧ HeapFree.Outcome q.unused := by
  obtain ⟨t,piece,abi,foot,ok,mem,correctness⟩ := callDrop e test args
  have site := args
  have space := e.dropSpace test u args
  have change : Stable (HeapFree.X86_64.owned u q.unused) u.mem t.mem := foot
  have live : Live s t (b+555) := by
    obtain ⟨fixed,pc,sp,run⟩ := abi
    change t.rip = ret u at pc
    exact ⟨pc.trans site.ret,run,by rw [sp,site.sp,link,BitVec.sub_add_cancel],keepChain held fixed⟩
  rw [site.mem] at change
  have child := weaken change space
  have safe : Stable (Rest s q) (write (dropMem b s q) (link s) (b+555)) t.mem := weaken child (fun _ h => .inr (.inr h))
  exact ⟨t,piece,live,chain (linkRest st _) safe,ok,mem,correctness⟩

end Libp2p.StreamOpen.X86_64
