import Proofs.OnDialX86_64Small
import Proofs.HeapAllocX86_64Start
import Proofs.OnDialX86_64Row
namespace Libp2p.OnDial.X86_64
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




theorem moveAddress (e : Boundary r b s q) (d : Live s t (b+153)) (mem : t.mem = allocated b s q)
    (h : Stable (Rest s q) (ins s) (allocated b s q)) (nz : offset q ≠ 0)
    (r0 : t.regs.rdi = ptr s) (r1 : t.regs.rsi = arg s) (r2 : t.regs.rdx = out s) (r3 : t.regs.rcx = offset q) (r4 : t.regs.r8 = word q.count) (r5 : t.regs.r9 = cursor (out s) q) (r6 : t.regs.r10 = word (room q)) (r7 : t.regs.r11 = q.token) :
    ∃ u, Part r b s q (copyPath) t u ∧ Live s u (b+200) ∧ u.mem = fields write (ptr s) q (allocated b s q) ∧ u.regs.rdi = ptr s ∧ u.regs.rsi = arg s ∧ u.regs.rdx = out s ∧ u.regs.r8 = word q.count ∧ u.regs.r9 = cursor (out s) q ∧ u.regs.r10 = word (room q) ∧ u.regs.rcx = row (ptr s) q ∧ u.regs.rax = word q.idLen := by
  have regs := d.regs
  unfold Kept at regs
  have im := loaded e (allChanges h)
  have w0 := (rowRights e nz 24 (by decide)).2
  have h0 := writeRow e nz h 24 (by decide) q.token
  have i0 := loaded e (allChanges h0)
  have a1 := (eventRead e h0 24 (by decide)).trans e.fields.addr0
  have g1 := e.eventR 24 (by decide)
  have w1 := (rowRights e nz 32 (by decide)).2
  have h1 := writeRow e nz h0 32 (by decide) q.addr0
  have i1 := loaded e (allChanges h1)
  have a2 := (eventRead e h1 32 (by decide)).trans e.fields.addr1
  have g2 := e.eventR 32 (by decide)
  have w2 := (rowRights e nz 40 (by decide)).2
  have h2 := writeRow e nz h1 40 (by decide) q.addr1
  have i2 := loaded e (allChanges h2)
  have a3 := (eventRead e h2 40 (by decide)).trans e.fields.addr2
  have g3 := e.eventR 40 (by decide)
  have w3 := (rowRights e nz 48 (by decide)).2
  have h3 := writeRow e nz h2 48 (by decide) q.addr2
  have i3 := loaded e (allChanges h3)
  have a4 := (eventRead e h3 48 (by decide)).trans e.fields.addr3
  have g4 := e.eventR 48 (by decide)
  have w4 := (rowRights e nz 56 (by decide)).2
  have h4 := writeRow e nz h3 56 (by decide) q.addr3
  have i4 := loaded e (allChanges h4)
  have a5 := (eventRead e h4 56 (by decide)).trans e.fields.idLen
  have g5 := e.eventR 56 (by decide)
  have w5 := (rowRights e nz 72 (by decide)).2
  have h5 := writeRow e nz h4 72 (by decide) (word q.idLen)
  have i5 := loaded e (allChanges h5)

  simp [row,word,read,write,ptr,arg,out,link,BitVec.add_assoc] at im r0 r1 r2 r3 r4 r5 r6 r7 w0 i0 a1 g1 w1 i1 a2 g2 w2 i2 a3 g3 w3 i3 a4 g4 w4 i4 a5 g5 w5 i5
  let path := copyPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (b+200) ∧ (roll t path).mem = fields write (ptr s) q (allocated b s q) ∧ (roll t path).regs.rdi = ptr s ∧ (roll t path).regs.rsi = arg s ∧ (roll t path).regs.rdx = out s ∧ (roll t path).regs.r8 = word q.count ∧ (roll t path).regs.r9 = cursor (out s) q ∧ (roll t path).regs.r10 = word (room q) ∧ (roll t path).regs.rcx = row (ptr s) q ∧ (roll t path).regs.rax = word q.idLen := by
    simp [path,copyPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      im,r0,r1,r2,r3,r4,r5,r6,r7,w0,i0,a1,g1,w1,i1,a2,g2,w2,i2,a3,g3,w3,i3,a4,g4,w4,i4,a5,g5,w5,i5,fields,row,BitVec.add_comm (offset q) s.regs.rdi,show ∀ y : Word, offset q + (s.regs.rdi+y) = s.regs.rdi + (offset q+y) from fun _ => by bv_omega,
      event,eventAt,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,out,link,word]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part AtIndex
  rw [← show trace t (copyPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)

theorem fieldsStable (e : Boundary r b s q) (h : Stable (Rest s q) (ins s) (allocated b s q)) (nz : offset q ≠ 0) :
    Stable (Rest s q) (ins s) (fields write (ptr s) q (allocated b s q)) := by
  have h0 := writeRow e nz h 24 (by decide) q.token
  have h1 := writeRow e nz h0 32 (by decide) q.addr0
  have h2 := writeRow e nz h1 40 (by decide) q.addr1
  have h3 := writeRow e nz h2 48 (by decide) q.addr2
  have h4 := writeRow e nz h3 56 (by decide) q.addr3
  have h5 := writeRow e nz h4 72 (by decide) (word q.idLen)
  exact h5

end Libp2p.OnDial.X86_64
