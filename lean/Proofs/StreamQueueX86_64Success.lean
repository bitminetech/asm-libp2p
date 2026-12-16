import Proofs.StreamQueueX86_64Loop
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




theorem success (e : Boundary r b s q) {a d : Word} (len : q.count ≠ 0) (nz : q.offset ≠ 0)
    (h : Held s t (b+131) a d 0)
    (m : t.mem = emit Mem.write (dst (ptr s) q) (linked b s q) q.bytes)
    (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment r b t (okTrace b) u ∧ Resume b s u q := by
  obtain ⟨⟨live,kept⟩,sp,pc,_⟩ := h
  have im := loaded e st
  have endPC : canonical (b+143#64) = true := e.donePC
  let xs : List (Fin 41) := [36, 37]
  have check : Located b t xs ∧ trace t xs = okTrace b ∧
      Fixed s (roll t xs) ∧ (roll t xs).regs.rsp = frame s ∧ (roll t xs).rip = b+143 ∧ (roll t xs).regs.rax = 0 ∧ (roll t xs).mem = t.mem := by
    simp [Fixed,Kept,xs,roll,trace,Located,effect,load,store,plus,callEffect,branch,observationAt,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,BitVec.sub_eq_add_neg,BitVec.add_assoc,writeWord,
      ShellSize.X86_64.trunc_quad,IdxDel.X86_64.zeroFlag,OnStreamClose.X86_64.neFlag,
      ptr,arg,src,live,pc,sp,im,
      okTrace,endPC,show Value.trunc .d 0#64 = 0#64 by rfl]
    exact kept
  obtain ⟨loc,tr,ready⟩ := check
  have grant : ∀ o ∈ trace t xs, permits r o := by
    rw [tr]
    simp [okTrace,permits]
  have run := loc.run e.code grant
  rw [tr] at run
  obtain ⟨fix,stack,next,val,mm⟩ := ready
  have stat : status q = 0 := by rw [status,if_neg len,if_neg nz]
  have same : t.mem = result b s q := by
    rw [result,if_neg len,reference,if_neg len]
    dsimp only
    rw [if_neg nz]; exact m
  refine ⟨_,run,fix,stack,next,val.trans stat.symm,mm.trans same,by rw [mm]; exact st⟩

theorem middle (e : Boundary r b s q) (len : q.count ≠ 0) (h : AfterAlloc b s t q) :
    ∃ u, Segment r b t (middleTrace b s q) u ∧ Resume b s u q := by
  unfold middleTrace
  by_cases zero : q.offset = 0
  · rw [if_pos zero]; exact failed e len zero h
  rw [if_neg zero]
  obtain ⟨v,start,hv⟩ := ready e zero h
  have paths : ∃ w, Segment r b v (inspectTrace b s q ++ attachTrace b s q) w ∧ Prepared b s w q := by
    cases tail : q.tail with
    | none => exact headPath e zero tail hv
    | some z => exact tailPath e zero tail hv
  obtain ⟨w,step,hw⟩ := paths
  obtain ⟨y,last,hy,mem⟩ := commit e zero hw
  have fit := e.valid.heap.request
  rw [e.valid.count] at fit
  have ht : Held s y (copyPC b q.count) (src s) (dst (ptr s) q) (word q.count) := by
    rw [copyPC,if_neg len]; exact hy
  obtain ⟨z,body,hz,m,st⟩ := copyAll e q.bytes (src s) (dst (ptr s) q) fit ht
    (by rw [mem]; exact linkedStable e.valid zero b s)
    (fun i hi => ⟨e.borrowed i hi,e.byteR i hi⟩) e.bytes
    (fun i hi => ⟨.inr (.inr ⟨zero,.inr (.inr (.inr ⟨i,hi,rfl⟩))⟩),e.byteW zero i hi⟩)
  rw [mem] at m
  obtain ⟨u,done,out⟩ := success e len zero hz m st
  exact ⟨u,start.append (((step.append last).append body).append done),out⟩

end Libp2p.StreamQueue.X86_64
