import Proofs.ConnNewX86_64Select
namespace Libp2p.ConnNew.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)


def pending (b : Word) (s : Cpu) (q : Request) :=
  let a := buffer b s q (checked b s q)
  if rx q = 0 then write (write a (ptr s+slot q) (header q &&& 0xffffffff)) (out s) 0
  else write a (ptr s+slot q+128) (rx q)

theorem rowRest (e : Boundary r b s q) (h : Stable (Rest s q) (saved s) m)
    (nz : slot q ≠ 0) (i : Nat) (hi : i+8 ≤ 1680) (x : Word) :
    Stable (Rest s q) (saved s) (write m (ptr s+slot q+word i) x) :=
  wrote h (fun _ a => .inr (.inr (.inl (rowWord e.valid nz s i hi a))))

theorem rowGrant (e : Boundary r b s q) (nz : slot q ≠ 0) (i : Nat) (hi : i+8 ≤ 1680) :
    r.read (ptr s+slot q+word i) 8 ∧ r.write (ptr s+slot q+word i) 8 := by
  rw [rowAddress]
  exact e.stateRights _ (rowFit e.valid nz hi)

theorem pendingRest (e : Boundary r b s q) (nz : slot q ≠ 0) :
    Stable (Rest s q) (saved s) (pending b s q) := by
  have h := heapRest e.valid b s
  unfold pending
  dsimp only
  split
  · have w := rowRest e h nz 0 (by decide) (header q &&& 0xffffffff)
    simp only [show word 0 = 0#64 from rfl,BitVec.add_zero] at w
    exact wrote w (fun _ a => .inr (.inr (.inr a)))
  · exact rowRest e h nz 128 (by decide) _
theorem receiveHeap (e : Boundary r b s q) (d : Live s t (b+123))
    (mem : t.mem = buffer b s q (checked b s q)) (nz : slot q ≠ 0) :
    ∃ u, Part r b s q (receivePath q) t u ∧ Live s u (if rx q = 0 then b+267 else b+183) ∧ u.mem = pending b s q ∧ (rx q ≠ 0 → Args s u q) := by
  have regs := d.regs
  unfold Kept at regs
  have h := heapRest e.valid b s
  have im := loaded e (allChanges h)
  have r0 := (e.stack 0 (by decide)).1
  have r8 := (e.stack 8 (by decide)).1
  have r16 := (e.stack 16 (by decide)).1
  have r56 := (e.stack 56 (by decide)).1
  have x := keep0 e h
  have y := keep8 e h
  have z := keep16 e h
  have g := e.resultRights
  have value := heapSlot e
  have val56 := heapValue (m:=checked b s q) e
  have hv := heapHeader e nz
  have rg := rowGrant e nz 0 (by decide)
  have wg := (rowGrant e nz 128 (by decide)).2
  have w := rowRest e h nz 0 (by decide) (header q &&& 0xffffffff)
  simp only [show word 0 = 0#64 from rfl,BitVec.add_zero] at w
  have im1 := loaded e (allChanges w)
  have w' := wrote w (p:=out s) (v:=0) (fun _ a => .inr (.inr (.inr a)))
  have im2 := loaded e (allChanges w')
  have c267 : canonical (b+267#64) = true := e.c267
  have c170 : canonical (b+170#64) = true := e.c170
  have sw : slot q + ptr s = ptr s + slot q := BitVec.add_comm _ _
  have sw' (n : Word) : slot q + (ptr s+n) = ptr s + (slot q+n) :=
    by rw [← BitVec.add_assoc,sw,BitVec.add_assoc]
  simp [word,read,write,ptr,arg,out,link,BitVec.add_assoc] at im im1 im2 r0 r8 r16 r56 x y z g value val56 hv rg wg sw sw'
  let path := receivePath q
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (if rx q = 0 then b+267 else b+183) ∧ (roll t path).mem = pending b s q ∧ (rx q ≠ 0 → Args s (roll t path) q) := by
    by_cases hr : rx q = 0#64 <;> simp [path,receivePath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      show q.flags &&& 1024#64 = quic q from rfl,im,im1,im2,r0,r8,r16,r56,x,y,z,g,value,val56,hv,rg,wg,sw,sw',pending,Args,hr,c170,c267,Value.trunc,Size.mask,BitVec.and_assoc,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (receivePath q) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)


end Libp2p.ConnNew.X86_64
