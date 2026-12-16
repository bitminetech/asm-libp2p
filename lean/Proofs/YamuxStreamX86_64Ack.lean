import Proofs.YamuxStreamX86_64Create
namespace Libp2p.YamuxStream.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)


theorem connCreating (e : Boundary r b s q) :
    read (creating b s q) (frame s+48) = ptr s+conn q := by
  unfold creating requested incremented
  refine Eq.trans (skipWrite (apartLink s 48 (by decide))) ?_
  refine Eq.trans (skipWrite (apartFrame (s:=s) (j:=48) (k:=24) (by decide) (by decide) (by decide))) ?_
  refine Eq.trans (skipWrite (apartFrame (s:=s) (j:=48) (k:=56) (by decide) (by decide) (by decide))) ?_
  exact connFound e

theorem incCreating (_e : Boundary r b s q) :
    read (creating b s q) (frame s+56) = q.backlog+1 := by
  unfold creating requested incremented
  refine Eq.trans (skipWrite (apartLink s 56 (by decide))) ?_
  refine Eq.trans (skipWrite (apartFrame (s:=s) (j:=56) (k:=24) (by decide) (by decide) (by decide))) ?_
  exact stored _ _ _

theorem ownerSub (v : Valid q) (k n : Nat) (hk : k+n ≤ 1680)
    {y : Word} (g : Region (ptr s+conn q+word k) n y) :
    Region (ptr s) q.stream.extent y := by
  have loc : ptr s + word ((conn q).toNat+k) = ptr s+conn q+word k := by
    simp [word,BitVec.ofNat_add,BitVec.add_assoc]
  rw [←loc] at g
  have := ownerRange v
  exact sub _ (fixed v (by omega)) g

theorem ackStage (e : Boundary r b s q) (st : Stable (Rest s q) (saved s) m)
    (nz : StreamNew.slot q.stream ≠ 0) :
    Stable (Rest s q) (saved s) (write m (ptr s+StreamNew.slot q.stream+24) 4) :=
  wrote st (fun _ h => .inr (.inr (.inr (.inl (StreamNew.X86_64.rowWord e.valid.stream nz s 24 (by decide) h)))))

theorem countStage (e : Boundary r b s q) (st : Stable (Rest s q) (saved s) m) :
    Stable (Rest s q) (saved s) (write m (ptr s+conn q+1536) (q.backlog+1)) :=
  wrote st (fun _ h => .inr (.inr (.inr (.inl (ownerSub e.valid 1536 8 (by decide) h)))))

theorem postAck (e : Boundary r b s q) (nz : StreamNew.slot q.stream ≠ 0)
    (j : Nat) (hj : j+8 ≤ 72) :
    read (write m (ptr s+StreamNew.slot q.stream+24) 4) (frame s+word j) =
      read m (frame s+word j) := by
  apply skipWrite
  intro y d g
  exact (e.stackApart y (.inl (sub j hj d))).1
    (StreamNew.X86_64.rowWord e.valid.stream nz s 24 (by decide) g)
theorem stepNew (e : Boundary r b s q) (d : Live s t (b+206)) (mem : t.mem = m)
    (st : Stable (Rest s q) (saved s) m)
    (v : read m (out s) = StreamNew.slot q.stream) :
    ∃ u, Part r b s q (testNewPath) t u ∧ Live s u (if StreamNew.slot q.stream = 0 then b+253 else b+219) ∧ u.mem = m ∧ u.regs.rax = StreamNew.slot q.stream := by
  have regs := d.regs
  unfold Kept at regs
  have im := loaded e (allChanges st)
  have x := keep16 e st
  have g := (e.stack 16 (by decide)).1
  have gr := e.resultRights.1
  have canon : canonical (b+253#64) = true := e.c253
  simp [word,read,write,ptr,arg,out,link,BitVec.add_assoc] at im x g gr v
  let path := testNewPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (if StreamNew.slot q.stream = 0 then b+253 else b+219) ∧ (roll t path).mem = m ∧ (roll t path).regs.rax = StreamNew.slot q.stream := by
    by_cases hz : StreamNew.slot q.stream = 0#64 <;> simp [path,testNewPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      im,x,g,gr,v,hz,canon,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (testNewPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)

theorem stepAck (e : Boundary r b s q) (d : Live s t (b+219)) (mem : t.mem = m)
    (st : Stable (Rest s q) (saved s) m)
    (nz : StreamNew.slot q.stream ≠ 0)
    (val : t.regs.rax = StreamNew.slot q.stream)
    (co : read m (frame s+48) = ptr s+conn q)
    (inc : read m (frame s+56) = q.backlog+1) :
    ∃ u, Part r b s q (ackPath) t u ∧ Live s u (b+284) ∧ u.mem = write (write m (ptr s+StreamNew.slot q.stream+24) 4) (ptr s+conn q+1536) (q.backlog+1) := by
  have regs := d.regs
  unfold Kept at regs
  have im := loaded e (allChanges st)
  have stage := ackStage e st nz
  have im2 := loaded e (allChanges stage)
  have im3 := loaded e (allChanges (countStage e stage))
  have x := keep0 e st
  have gx := (e.stack 0 (by decide)).1
  have gc := (e.stack 48 (by decide)).1
  have gi := (e.stack 56 (by decide)).1
  have cp := (postAck (m:=m) e nz 48 (by decide)).trans co
  have count := (postAck (m:=m) e nz 56 (by decide)).trans inc
  have lo := StreamNew.X86_64.rowFit e.valid.stream nz (i:=24) (by decide)
  have w1 := (e.stateRights _ lo).2
  have loc : ptr s+word ((StreamNew.slot q.stream).toNat+24) = ptr s+StreamNew.slot q.stream+24 := by
    simp [word,BitVec.ofNat_add,BitVec.add_assoc]
  rw [loc] at w1
  have := ownerRange e.valid
  have w2 := (e.stateRights ((conn q).toNat+1536) (fixed e.valid (by omega))).2
  have loc2 : ptr s+word ((conn q).toNat+1536) = ptr s+conn q+1536 := by
    simp [word,BitVec.ofNat_add,BitVec.add_assoc]
  rw [loc2] at w2
  have canon : canonical (b+284#64) = true := e.c284
  have reorder : StreamNew.slot q.stream+(s.regs.rdi+24#64) = s.regs.rdi+(StreamNew.slot q.stream+24#64) := by bv_omega
  simp [word,read,write,ptr,arg,out,link,BitVec.add_assoc] at im im2 im3 x gx gc gi cp count val w1 w2
  let path := ackPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (b+284) ∧ (roll t path).mem = write (write m (ptr s+StreamNew.slot q.stream+24) 4) (ptr s+conn q+1536) (q.backlog+1) := by
    simp [path,ackPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      im,im2,im3,x,gx,gc,gi,cp,count,val,w1,w2,canon,reorder,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (ackPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)


end Libp2p.YamuxStream.X86_64
