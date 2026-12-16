import Proofs.StreamQueueInputs
import Proofs.StreamQueueX86_64Start
namespace Libp2p.StreamQueue.X86_64
open X86 hiding Region
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {m n : Mem} {r : Rights} {b : Val} {s t u : Cpu} {q : Request}




def AfterAlloc (b : Word) (s t : Cpu) (q : Request) :=
  Fixed s t ∧ t.regs.rsp = frame s ∧ t.rip = b+33 ∧ t.mem = postAlloc b s q

theorem Fixed.next (h : Fixed s t) (abi : GSAlloc.X86_64.Preserved t u) : Fixed s u := by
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

theorem allocReturn (h : ToAlloc b s t) : GSAlloc.X86_64.ret t = b+33 := by
  obtain ⟨_,_,_,_,sp,mem⟩ := h
  rw [GSAlloc.X86_64.ret,mem,sp,spill,readStored]

theorem allocEntry (e : Boundary r b s q) (nz : q.count ≠ 0) (h : ToAlloc b s t) :
    GSAlloc.X86_64.Boundary (heapRights r) (b-272) t q.heap := by
  have d := e.alloc nz
  have retEq := allocReturn h
  obtain ⟨⟨live,_⟩,pc,base,key,sp,mem⟩ := h
  have st : Stable (localBytes s) s.mem t.mem := mem.symm ▸ spillStable s b
  change GSAlloc.X86_64.ptr t = ptr s at base
  change GSAlloc.X86_64.out t = arg s at key
  obtain ⟨al,fit,rd⟩ := stackSlot e
  refine ⟨d.valid,?_,pc,live,d.code,d.upper,d.c25,d.c62,d.c65,d.c99,d.c149,d.c173,d.c237,d.c260,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold GSAlloc.X86_64.ImageLoaded
    rw [← d.codeImage]
    apply List.map_congr_left
    intro i hi
    exact congrArg UInt8.ofBitVec (st _ (e.allocCode i (List.mem_range.mp hi)))
  · unfold GSAlloc.X86_64.arg
    rw [base,key]
    exact inputs d.valid d.fields (keep st (fun j hj x => e.countApart j hj (.inl x)))
      (fun i hi => keep st (e.heapStack i hi))
  · rw [base]; exact d.stateSpan
  · unfold GSAlloc.X86_64.arg; rw [key]; exact d.argSpan
  · rw [key]; exact d.outSpan
  · unfold GSAlloc.X86_64.arg; rw [base,key]; exact d.aligned
  · unfold GSAlloc.X86_64.arg GSAlloc.X86_64.owned; rw [base,key]; exact d.request
  · rw [base,key]; exact d.output
  · unfold GSAlloc.X86_64.arg; rw [key]; exact d.readArg
  · rw [key]; exact d.writeOut
  · rw [base]; exact d.slotRights
  · rw [sp]; exact al
  · rw [sp]; exact fit
  · unfold GSAlloc.X86_64.owned
    rw [base,key,sp,retEq]
    exact fun x hx => ⟨(d.separate x hx).1,e.resumeClear x hx⟩
  · rw [sp]; exact rd
  · rw [retEq]; exact e.afterAlloc
  · rw [retEq]
    intro i hi
    have bound : ∀ j ∈ GSAlloc.X86_64.offsets, j < 270 := by decide +kernel
    have := bound i hi
    intro eq
    have eq' := congrArg BitVec.toNat eq
    simp [BitVec.toNat_add,BitVec.toNat_sub] at eq'
    omega

theorem alloc (e : Boundary r b s q) (nz : q.count ≠ 0) (h : ToAlloc b s t) :
    ∃ u, GSAlloc.X86_64.Segment (heapRights r) (b-272) t (allocTrace b s q) u ∧ AfterAlloc b s u q := by
  obtain ⟨u,run,abi,_,mem,_⟩ := GSAlloc.X86_64.verified (allocEntry e nz h)
  have ra := allocReturn h
  obtain ⟨fix,_,base,key,sp,m⟩ := h
  change GSAlloc.X86_64.ptr t = ptr s at base
  change GSAlloc.X86_64.out t = arg s at key
  unfold GSAlloc.X86_64.Run GSAlloc.X86_64.events at run
  have same : GSAlloc.X86_64.record (b-272) t q.heap = GSAlloc.X86_64.record (b-272) {s with regs := {s.regs with rsp := slot s}} q.heap := by
    funext action
    cases action <;> simp only [GSAlloc.X86_64.record,GSAlloc.X86_64.arg,base,key,sp] <;> rfl
  rw [same] at run
  unfold GSAlloc.X86_64.result at mem
  rw [base,key,m] at mem
  refine ⟨_,run,fix.next abi,?_,abi.2.1.trans ra,mem⟩
  rw [abi.2.2.1,sp,slot]
  bv_omega


end Libp2p.StreamQueue.X86_64
