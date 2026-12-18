import Proofs.ShellBindX86_64WindowsBranches
namespace Libp2p.ShellBind.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {q : Request}


variable {fd err : Word} {old : Mem}

theorem Good.table (e : Boundary r b s q) (h : Good s q old m) (p v : Word)
    (inside : ∀ x, Region p 8 x → pending s x) :
    Good s q (store old p v) (store m p v) := by
  have st : Stable (pending s) m (store m p v) := (reflStable _ m).word (v:=v) inside
  refine ⟨thenWrite h.stable (widen st (fun _ hit => .inr (.inr (.inl hit)))),h.same.word,h.save.keep st ?_⟩
  rintro x hit ⟨j,_,hi,hx⟩
  exact e.distinct x (.inl (protectSlot s j (by omega) x hx)) hit

def installed (s : Cpu) (q : Request) (fd : Word) (m : Mem) :=
  store (store (store m (result s+8) (word q.count)) (slotPtr s q.count) fd)
    (context s+96) (word (q.count+1))

theorem installStep (e : Boundary r b s q) (good : Good s q old m)
    (count : m.readSize .q (context s+96) = word q.count) (space : q.count < 4)
    (h : StateAt b s 378 m v) (c : cursor s q v) (token : v.regs.r14 = fd) :
    ∃ u, Single r b v (installTrace b s (slotPtr s q.count)) u ∧
      StateAt b s 430 (installed s q fd m) u ∧
      Good s q (installed s q fd old) (installed s q fd m) := by
  have addr : slotPtr s q.count = context s+96+word (8+8*q.count) := by
    simp [slotPtr,word,BitVec.ofNat_add,← BitVec.add_assoc]
    rw [BitVec.add_assoc]; rfl
  have cap (x : Word) (hit : Region (slotPtr s q.count) 8 x) : pending s x := by
    rw [addr] at hit
    exact slice (by omega : 8+8*q.count+8 ≤ 40) hit
  have first (x : Word) (hit : Region (context s+96) 8 x) : pending s x :=
    slice (k:=0) (n:=8) (by decide) (by simpa [word] using hit)
  have g1 := good.recordWord e 8 (by decide) (word q.count)
  have g2 := g1.table e _ fd cap
  have g3 := g2.table e _ (word (q.count+1)) first
  obtain ⟨ip,live,stk,held,mem⟩ := h
  obtain ⟨ct,ev,nv⟩ := c
  have im := loaded e good.stable
  have im1 := loaded e g1.stable
  have im2 := loaded e g2.stable
  have im3 := loaded e g3.stable
  have rd := e.counters.1
  have wc := e.counters.2
  have ws := e.table q.count space
  suffices ∃ u, Single r b v (installTrace b s (slotPtr s q.count)) u ∧
      StateAt b s 430 (installed s q fd m) u by
    obtain ⟨u,path,atEnd⟩ := this
    exact ⟨u,path,atEnd,g3⟩
  obtain ⟨k6,k7,k8⟩ := held
  have ok90 : canonical (b+430#64) = true := e.targets 430 (by decide)
  have wr := e.data 8 (by decide)
  have slot : context s + (BitVec.ofNat 64 q.count * 8#64 + 104#64) = slotPtr s q.count := by
    have eq : q.count = 0 ∨ q.count = 1 ∨ q.count = 2 ∨ q.count = 3 := by omega
    rcases eq with h|h|h|h <;> rw [h] <;> rfl
  simp [word,store,BitVec.ofNat_add,BitVec.add_assoc] at im1 im2 im3 count rd wc ws wr
  apply execute (xs:=installPath) e
  simp only [StateAt]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,readSite,writeSite,instructions,sites,offsets,
    Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
    Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,
    Flags.logic,Flags.sub,Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,
    fullMask,word,BitVec.add_assoc,store,Held,installPath,
    installTrace,ip,live,stk,mem,ct,
    ev,nv,token,im,installed,BitVec.ofNat_add,
    k6,k7,k8,ok90,wr,im1,
    im2,im3,count,slot,rd,wc,
    ws]

theorem failureStep (e : Boundary r b s q) (good : Good s q old m)
    (h : StateAt b s 426 m v) (c : cursor s q v) (value : v.regs.r15 = err) :
    ∃ u, Single r b v (failureTrace b s) u ∧
      StateAt b s 430 (store m (result s) err) u ∧
      Good s q (store old (result s) err) (store m (result s) err) := by
  have g := good.recordWord e 0 (by decide) err
  have wr := e.data 0 (by decide)
  simp [word] at wr g
  obtain ⟨ip,live,stk,held,mem⟩ := h
  obtain ⟨ct,ev,nv⟩ := c
  have im := loaded e good.stable
  suffices ∃ u, Single r b v (failureTrace b s) u ∧
      StateAt b s 430 (store m (result s) err) u by
    obtain ⟨u,path,atEnd⟩ := this
    exact ⟨u,path,atEnd,g⟩
  obtain ⟨k6,k7,k8⟩ := held
  apply execute (xs:=failurePath) e
  simp only [StateAt]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,readSite,writeSite,instructions,sites,offsets,
    Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
    Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,
    Flags.logic,Flags.sub,Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,
    fullMask,word,BitVec.add_assoc,store,Held,failurePath,
    failureTrace,ip,live,stk,mem,ct,
    ev,nv,value,im,wr,k6,
    k7,k8]

end Libp2p.ShellBind.X86_64.Windows
