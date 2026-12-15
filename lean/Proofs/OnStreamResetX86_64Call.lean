import Proofs.OnStreamResetX86_64Memory
import Proofs.OnStreamResetX86_64Setup
import Proofs.OnStreamResetInput
namespace Libp2p.OnStreamReset.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


structure Args (b : Word) (s t : Cpu) (q : Request) : Prop where
  pc : t.rip = b+400
  state : t.regs.rdi = s.regs.rdi
  request : t.regs.rsi = frame s
  sp : t.regs.rsp = link s
  mem : t.mem = staged b s q
  live : t.ms = none

theorem childLocal (a : Args b s t q) {x : Val} (h : StreamReset.X86_64.localBytes t x) :
    localBytes s x ∧ ¬Region (frame s) 8 x ∧ ¬Region (link s) 8 x := by
  change Region (t.regs.rsp-32) 32 x at h
  rw [a.sp] at h
  refine ⟨asRegion.mp (subrange (n:=32) 0 (by decide) (by simpa [bottom] using asRegion.mpr h)),?_,?_⟩
  all_goals
    rintro ⟨i,hi,eq⟩
    obtain ⟨j,hj,rfl⟩ := h
    unfold link at *
    bv_omega

theorem within (e : Boundary r b s q) (a : Args b s t q) {x : Val}
    (h : StreamReset.X86_64.owned t q.reset x) :
    owned s q x ∧ ¬Region (frame s) 8 x ∧ ¬Region (link s) 8 x := by
  rcases h with h|h
  · have g := childLocal a h
    exact ⟨.inl g.1,g.2⟩
  change Region t.regs.rdi q.reset.heap.extent x at h
  rw [a.state,←e.valid.extent] at h
  exact ⟨.inr h,fun z => e.disjoint x h (top z),fun z => e.disjoint x h (low z)⟩

theorem readRequest (s : Cpu) (q : Request) (b : Val) :
    read (staged b s q) (frame s) = word (OnStreamClose.slot q.row) := by
  have st : Stable (Region (link s) 8) (first s q) (staged b s q) := by
    unfold first staged write
    exact Stable.word (m:=first s q) (n:=first s q) (p:=link s) (v:=b+87)
      (fun _ _ => rfl) (fun _ h => h)
  have rd : read (first s q) (frame s) = word (OnStreamClose.slot q.row) := by
    unfold first read write;exact readStored _ _ _
  refine (st.read (p:=frame s) ?_).trans rd
  rintro _ ⟨i,hi,rfl⟩ ⟨j,hj,eq⟩
  unfold link at eq; bv_omega

theorem linkValue (a : Args b s t q) : StreamReset.X86_64.ret t = b+87 := by
  unfold StreamReset.X86_64.ret
  rw [a.sp,a.mem]
  unfold staged write
  exact readStored _ _ _

theorem boundary (e : Boundary r b s q) (h : found q) (a : Args b s t q) :
    StreamReset.X86_64.Boundary r (b+400) t q.reset := by
  have st : Stable (localBytes s) s.mem t.mem := by rw [a.mem]; exact stageStable _ _ _
  have hi := e.upper
  have al := e.alignedStack
  have sp := e.space
  refine ⟨e.valid.queue h,?_,a.pc,a.live,e.resetCode,?_,e.leafCode,e.lower,e.canonicalLeaf,
    e.canonicalNext,e.loopTarget,e.exitTarget,e.c77,e.c127,e.c130,e.c141,e.c161,e.c195,e.c198,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold StreamReset.X86_64.ImageLoaded
    rw [←e.reset]
    apply List.map_congr_left
    intro i hi
    apply congrArg UInt8.ofBitVec
    exact st _ fun hz => (e.separate _ (.inl hz)).2.1 ⟨i,List.mem_range.mp hi,rfl⟩
  · unfold HeapFree.X86_64.ImageLoaded
    rw [←e.callee]
    apply List.map_congr_left
    intro i hi
    apply congrArg UInt8.ofBitVec
    exact st _ fun hz => (e.separate _ (.inl hz)).2.2.1 ⟨i,List.mem_range.mp hi,rfl⟩
  · change (b+400).toNat + 96 ≤ 2^64
    bv_omega
  · rw [a.state,a.request]
    apply inputAt e.valid h e.fields
    · rw [a.mem];exact readRequest _ _ _
    intro i si
    apply st.read
    intro x hx
    exact e.disjoint _ (asRegion.mp (subrange i (by rw [e.valid.extent];exact si.2) (asRegion.mpr hx)))
  · rw [a.request,slotEq];exact (e.stack 40 (by decide)).1
  · rw [a.request]; unfold frame; bv_omega
  · rw [a.request]; unfold frame; bv_omega
  · intro i si
    rw [a.state]
    exact ⟨e.loads _ si.1 (by rw [e.valid.extent];exact si.2),e.stores _ si⟩
  · rw [a.state,←e.valid.extent];exact e.stateSpan
  · rw [a.state];exact e.stateAlignment
  · rw [a.sp];unfold link frame;bv_omega
  · rw [a.sp];unfold link frame;bv_omega
  · rw [a.sp];unfold link frame;bv_omega
  · have g : StreamReset.X86_64.frame t = bottom s := by unfold StreamReset.X86_64.frame; rw [a.sp];rfl
    have f : StreamReset.X86_64.slot t = bottom s+8 := by rw [StreamReset.X86_64.slotEq,g]
    rintro x (rfl|rfl|rfl|rfl)
    · rw [g];simpa [word,StreamReset.word,HeapFree.word] using e.stack 0 (by decide)
    · rw [f];exact e.stack 8 (by decide)
    · rw [f,BitVec.add_assoc];exact e.stack 16 (by decide)
    · rw [f,BitVec.add_assoc];exact e.stack 24 (by decide)
  · intro x hx z
    change Region t.regs.rdi q.reset.heap.extent x at hx
    rw [a.state,←e.valid.extent] at hx
    exact e.disjoint _ hx (childLocal a z).1
  · intro x hx
    obtain ⟨own,req,ret⟩ := within e a hx
    have g := e.separate _ own
    rw [a.request,a.sp,linkValue a]
    exact ⟨g.2.1,g.2.2.1,req,ret,fun z => g.1 (asRegion.mp (subrange 87 (by decide +kernel) (asRegion.mpr z)))⟩
  · rw [a.sp,linkEq];exact (e.stack 32 (by decide)).1
  · rw [linkValue a];exact e.returnPC
  · intro off hoff
    rw [linkValue a]
    have le : ∀ i ∈ StreamReset.X86_64.offsets, i < 96 := by decide +kernel
    have lim := le off hoff
    bv_omega

end Libp2p.OnStreamReset.X86_64
