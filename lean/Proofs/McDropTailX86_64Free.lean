import Proofs.McDropTailX86_64Start
namespace Libp2p.McDropTail.X86_64
open X86 hiding Region
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {m n : Mem} {r : Rights} {b : Val} {s t u : Cpu} {q : Request}




def AfterFree (b : Word) (s t : Cpu) (q : Request) :=
  Fixed s t ∧ t.regs.rsp = frame s ∧ t.rip = b+31 ∧ t.mem = postFree b s q

def ToDel (b : Word) (s t : Cpu) (q : Request) :=
  Fixed s t ∧ t.regs.rsp = slot s ∧ t.rip = b-1744 ∧ ptr t = cells (ptr s) q ∧
  arg t = arg s+8 ∧ t.regs.rdx = table (ptr s) q ∧ t.mem = postPush b s q

theorem Fixed.next (h : Fixed s t) (abi : HeapFree.X86_64.Preserved t u) : Fixed s u := by
  obtain ⟨a,b,c,d,f,g,i,j,l,m,n⟩ := h.2
  obtain ⟨aa,bb,cc,dd,ff,gg,ii,jj,ll,mm,nn⟩ := abi.1
  exact ⟨abi.2.2.2,aa.trans a,bb.trans b,cc.trans c,dd.trans d,ff.trans f,gg.trans g,ii.trans i,
    jj.trans j,ll.trans l,mm.trans m,nn.trans n⟩

theorem stackSlot (e : Boundary r b s q) :
    (slot s).toNat % 16 = 8 ∧ (slot s).toNat + 8 ≤ 2^64 ∧ r.read (slot s) 8 := by
  have a := e.stackAlignment
  have b := e.space
  refine ⟨?_,?_,by simpa [word] using (e.stack 0 (by decide)).1⟩ <;>
    simp [slot,frame,BitVec.toNat_sub] <;> omega

theorem freeReturn (h : ToFree b s t) : HeapFree.X86_64.ret t = b+31 := by
  obtain ⟨_,_,_,_,sp,mem⟩ := h
  rw [HeapFree.X86_64.ret,mem,sp,spill,readStored]

theorem delReturn (h : ToDel b s t q) : IdxDel.X86_64.ret t = b+97 := by
  obtain ⟨_,sp,_,_,_,_,mem⟩ := h
  rw [IdxDel.X86_64.ret,mem,sp,postPush,readStored]

theorem freeEntry (e : Boundary r b s q) (nz : q.used ≠ 0) (h : ToFree b s t) :
    HeapFree.X86_64.Boundary (heapRights r) (b-50816) t q.heap := by
  have d := e.free nz
  have retEq := freeReturn h
  obtain ⟨⟨live,_⟩,pc,base,key,sp,mem⟩ := h
  have st : Stable (localBytes s) s.mem t.mem := mem.symm ▸ spillStable s b
  unfold ptr at base
  unfold arg at key
  obtain ⟨al,fit,rd⟩ := stackSlot e
  refine ⟨d.valid,?_,pc,live,d.code,d.c77,d.c127,d.c130,d.c141,d.c161,d.c195,d.c198,d.upper,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold HeapFree.X86_64.ImageLoaded
    rw [← d.codeImage]
    apply List.map_congr_left
    intro i hi
    exact congrArg UInt8.ofBitVec (st _ (e.freeCode i (List.mem_range.mp hi)))
  · rw [base,key]
    exact inputs d.fields (keep st e.argStack)
      (fun x hx => keep st (e.heapStack _ (HeapFree.totalSlots e.valid.heap x hx)))
  · rw [key]; exact d.input
  · rw [base]; exact d.grants
  · rw [key]; exact d.requestSpan
  · rw [key]; exact d.requestAlignment
  · rw [base]; exact d.stateSpan
  · rw [base]; exact d.stateAlignment
  · rw [sp]; exact al
  · rw [sp]; exact fit
  · unfold HeapFree.X86_64.owned
    rw [base,key,sp,retEq]
    intro x hx
    obtain ⟨i,hi,off,lt,eq⟩ := hx
    have away : ¬localBytes s x := by rw [eq]; exact e.heapStack i hi off lt
    have prev := d.separate x ⟨i,hi,off,lt,eq⟩
    refine ⟨prev.1,prev.2.1,?_,?_⟩
    · rintro ⟨j,hj,rfl⟩
      exact away ⟨j,by omega,rfl⟩
    · rintro ⟨j,hj,hx⟩
      have j0 : j = 0 := by omega
      subst j
      simp at hx
      exact (e.heapCode i hi off lt) (by rw [← eq,hx]; exact ⟨31,by decide,rfl⟩)
  · rw [sp]; exact rd
  · rw [retEq]; exact e.afterFree
  · rw [retEq]
    intro i hi
    have bound : ∀ j ∈ HeapFree.X86_64.offsets, j < 204 := by decide +kernel
    have := bound i hi
    intro eq
    have eq' := congrArg BitVec.toNat eq
    simp [BitVec.toNat_add,BitVec.toNat_sub] at eq'
    omega

theorem free (e : Boundary r b s q) (nz : q.used ≠ 0) (h : ToFree b s t) :
    ∃ u, HeapFree.X86_64.Segment (heapRights r) (b-50816) t (freeTrace b s q) u ∧ AfterFree b s u q := by
  obtain ⟨u,run,abi,_,mem,_⟩ := HeapFree.X86_64.verified (freeEntry e nz h)
  have ra := freeReturn h
  obtain ⟨fix,_,base,key,sp,m⟩ := h
  unfold ptr at base
  unfold arg at key
  unfold HeapFree.X86_64.Run HeapFree.X86_64.events at run
  rw [base,key,sp] at run
  unfold HeapFree.X86_64.result at mem
  rw [base,m] at mem
  refine ⟨_,run,fix.next abi,?_,abi.2.1.trans ra,mem⟩
  rw [abi.2.2.1,sp,slot]
  bv_omega

end Libp2p.McDropTail.X86_64
