import Proofs.GossipPeerUpX86_64StreamCongruence
import Proofs.HeapAllocX86_64Memory
import Proofs.OnOpenStreamX86_64Pack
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


theorem attemptReturn (e : Boundary r b s q) (args : attemptArgs b s u q m) (sel : selected q)
    (cm : Copied b s q m) (st : Stable (Rest s q) (spilled s) m)
    (why : read m (frame s+56) = 4) (held : Kept s u) :
    ∃ t, Piece r b s q u t .attempt ∧ Live s t (b+337) ∧
      t.mem = attempt b s m q.stream ∧ Stable (Rest s q) (spilled s) (attempt b s m q.stream) ∧
      read (attempt b s m q.stream) (frame s+56) = 4 ∧ StreamOpen.Correct q.stream := by
  have en := e.attemptEntry sel u m cm args
  obtain ⟨t,run,⟨abi,_,mem,foot⟩,ok⟩ := StreamOpen.X86_64.verified en
  have piece : Piece r b s q u t .attempt := ⟨m,args,en,run⟩
  have site := args.1
  have live : Live s t (b+337) := by
    obtain ⟨fixed,pc,sp,run⟩ := abi
    change t.rip = ret u at pc
    exact ⟨pc.trans site.ret,run,by rw [sp,site.sp,link,BitVec.sub_add_cancel],keepChain held fixed⟩
  let v := invoke s (b+337) (frame s+88) (frame s+128) (pack s q.stream m)
  have memory : t.mem = attempt b s m q.stream := by
    rw [mem]
    change StreamOpen.X86_64.result (b+9776) u q.stream = StreamOpen.X86_64.result (b+9776) v q.stream
    exact StreamOpen.X86_64.callerCongruence _ _ _ _ site.mem site.state site.input args.2 site.sp
  have change : Stable (StreamOpen.X86_64.owned u q.stream) u.mem t.mem := foot
  rw [site.mem,memory] at change
  refine ⟨t,piece,live,memory,?_,?_,ok⟩
  case refine_2 =>
    apply Eq.trans _ (packKeep e why)
    apply change.read
    intro x hx h
    rcases e.attemptSpace u m cm args x h with hd | hout
    · exact separateEdits e (sub 56 (by decide) hx) hd
    obtain ⟨j,hj,eq⟩ := hx
    obtain ⟨k,hk,eq'⟩ := hout
    bv_omega
  apply chain (linkRest (packSafe st) (b+337))
  apply weaken change
  intro x hx
  rcases e.attemptSpace u m cm args x hx with h|h
  · exact .inr (.inr h)
  · have edge : frame s+128 = frame s+56+word 72 := by unfold word; bv_omega
    rw [edge] at h
    exact .inl (sub 72 (by decide) h)

theorem openingValue (m : Mem) (b : Word) (s : Cpu) (q : Request) :
    read (attempt b s m q.stream) (frame s+128) = opened q := by
  unfold attempt StreamOpen.X86_64.result StreamOpen.reference
  have dst : StreamOpen.X86_64.out (invoke s (b+337) (frame s+88) (frame s+128) (pack s q.stream m)) = (frame s+128) := rfl
  rw [dst]
  unfold opened StreamOpen.opened StreamOpen.outcome
  split
  · exact stored _ _ _
  split
  · exact stored _ _ _
  split <;> exact stored _ _ _

end Libp2p.OnOpenStream.X86_64
