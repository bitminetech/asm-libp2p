import Proofs.OnAcceptedX86_64Small
import Proofs.HeapAllocX86_64Start
import Proofs.OnAcceptedX86_64Row
namespace Libp2p.OnAccepted.X86_64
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




def movePath : List (Fin 65) := [30, 31, 32, 33, 34, 35, 36, 37, 38]
def phasePath : List (Fin 65) := [39, 40, 41, 42, 43, 44]

theorem moveAddress (e : Boundary r b s q) (d : Live s t (b+137)) (mem : t.mem = allocated b s q)
    (h : Stable (Rest s q) (ins s) (allocated b s q))
    (nz : offset q ≠ 0)
    (r0 : t.regs.rdi = ptr s) (r1 : t.regs.rsi = arg s) (r2 : t.regs.rdx = out s) (r3 : t.regs.rcx = offset q) (r4 : t.regs.r8 = word q.count) (r5 : t.regs.r9 = cursor (out s) q) (r6 : t.regs.r10 = word (room q)) (r7 : t.regs.r11 = q.token) :
    ∃ u, Part r b s q (movePath) t u ∧ Live s u (b+172) ∧ u.mem = addressed s q (allocated b s q) ∧ u.regs.rdi = ptr s ∧ u.regs.rdx = out s ∧ u.regs.r8 = word q.count ∧ u.regs.r9 = cursor (out s) q ∧ u.regs.r10 = word (room q) ∧ u.regs.r11 = q.token ∧ u.regs.rcx = row (ptr s) q := by
  have regs := d.regs
  unfold Kept at regs
  have im := loaded e (allChanges h)
  have a0 := (eventRead e h 24 (by decide)).trans e.fields.addr0
  have g0 := (e.eventR 24 (by decide))
  have w0 := (rowRights e nz 32 (by decide)).2
  have h0 := writeRow e nz h 32 (by decide) q.addr0
  have i0 := loaded e (allChanges h0)
  have a1 := (eventRead e h0 32 (by decide)).trans e.fields.addr1
  have g1 := (e.eventR 32 (by decide))
  have w1 := (rowRights e nz 40 (by decide)).2
  have h1 := writeRow e nz h0 40 (by decide) q.addr1
  have i1 := loaded e (allChanges h1)
  have a2 := (eventRead e h1 40 (by decide)).trans e.fields.addr2
  have g2 := (e.eventR 40 (by decide))
  have w2 := (rowRights e nz 48 (by decide)).2
  have h2 := writeRow e nz h1 48 (by decide) q.addr2
  have i2 := loaded e (allChanges h2)
  have a3 := (eventRead e h2 48 (by decide)).trans e.fields.addr3
  have g3 := (e.eventR 48 (by decide))
  have w3 := (rowRights e nz 56 (by decide)).2
  have h3 := writeRow e nz h2 56 (by decide) q.addr3
  have i3 := loaded e (allChanges h3)
  have swap (x : Word) : offset q+(s.regs.rdi+x) = s.regs.rdi+(offset q+x) := by bv_omega
  have swap0 : offset q+s.regs.rdi = s.regs.rdi+offset q := BitVec.add_comm _ _

  simp [addressed,configured,setup,row,word,read,write,ptr,arg,out,link,BitVec.add_assoc] at im r0 r1 r2 r3 r4 r5 r6 r7 a0 g0 w0 i0 a1 g1 w1 i1 a2 g2 w2 i2 a3 g3 w3 i3
  let path := movePath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (b+172) ∧ (roll t path).mem = addressed s q (allocated b s q) ∧ (roll t path).regs.rdi = ptr s ∧ (roll t path).regs.rdx = out s ∧ (roll t path).regs.r8 = word q.count ∧ (roll t path).regs.r9 = cursor (out s) q ∧ (roll t path).regs.r10 = word (room q) ∧ (roll t path).regs.r11 = q.token ∧ (roll t path).regs.rcx = row (ptr s) q := by
    simp [path,movePath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      im,r0,r1,r2,r3,r4,r5,r6,r7,a0,g0,w0,i0,a1,g1,w1,i1,a2,g2,w2,i2,a3,g3,w3,i3,row,addressed,BitVec.add_assoc,swap,swap0,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,out,link,word]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (movePath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)

theorem setPhase (e : Boundary r b s q) (d : Live s t (b+172)) (mem : t.mem = addressed s q (allocated b s q))
    (h : Stable (Rest s q) (ins s) (allocated b s q))
    (nz : offset q ≠ 0)
    (v : View read (ptr s) (frame s+48) q.allocation (allocated b s q) (word (OnAccepted.start q)))
(r0 : t.regs.rdi = ptr s) (r2 : t.regs.rdx = out s) (r4 : t.regs.r8 = word q.count) (r5 : t.regs.r9 = cursor (out s) q) (r6 : t.regs.r10 = word (room q)) (r7 : t.regs.r11 = q.token) (rowPtr : t.regs.rcx = row (ptr s) q) :
    ∃ u, Part r b s q (phasePath) t u ∧ Live s u (if room q < 32 then b+271 else b+197) ∧ u.mem = configured b s q ∧ u.regs.rdi = ptr s ∧ u.regs.rdx = out s ∧ u.regs.r8 = word q.count ∧ u.regs.r9 = cursor (out s) q ∧ u.regs.r11 = q.token ∧ u.regs.rsi = header q := by
  have regs := d.regs
  unfold Kept at regs
  have im := loaded e (allChanges h)
  have rn : room q % 18446744073709551616 = room q := roomNat e.valid
  have val : read (addressed s q (allocated b s q)) (row (ptr s) q) = header q :=
    (priorHeader s q (allocated b s q)).trans (v.2 nz).1
  have move := enterSecurity q
  have ca : canonical (b+271#64) = true := e.cUndo
  have h0 := writeRow e nz h 32 (by decide) q.addr0
  have h1 := writeRow e nz h0 40 (by decide) q.addr1
  have h2 := writeRow e nz h1 48 (by decide) q.addr2
  have h3 := writeRow e nz h2 56 (by decide) q.addr3
  have i3 := loaded e (allChanges h3)
  have gr := (rowRights e nz 0 (by decide)).1
  have gw := (rowRights e nz 0 (by decide)).2
  have last := loaded e (allChanges (configuredRest e nz h))

  simp [addressed,configured,setup,row,word,read,write,ptr,arg,out,link,BitVec.add_assoc] at val move r0 r2 r4 r5 r6 r7 rowPtr i3 gr gw last ca
  let path := phasePath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (if room q < 32 then b+271 else b+197) ∧ (roll t path).mem = configured b s q ∧ (roll t path).regs.rdi = ptr s ∧ (roll t path).regs.rdx = out s ∧ (roll t path).regs.r8 = word q.count ∧ (roll t path).regs.r9 = cursor (out s) q ∧ (roll t path).regs.r11 = q.token ∧ (roll t path).regs.rsi = header q := by
    by_cases hz : room q < 32 <;> simp [path,phasePath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      val,move,r0,r2,r4,r5,r6,r7,rowPtr,i3,gr,gw,last,ca,row,configured,setup,move,rn,hz,Nat.not_le,Nat.not_lt,show (32#64).toNat = 32 by decide,below,BitVec.lt_def,BitVec.add_comm 8589934592#64 (header q),addressed,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,out,link,word]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (phasePath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)

theorem prepare (e : Boundary r b s q) (d : Live s t (b+137)) (mem : t.mem = allocated b s q)
    (h : Stable (Rest s q) (ins s) (allocated b s q))
    (nz : offset q ≠ 0)
    (v : View read (ptr s) (frame s+48) q.allocation (allocated b s q) (word (OnAccepted.start q)))
    (r0 : t.regs.rdi = ptr s) (r1 : t.regs.rsi = arg s) (r2 : t.regs.rdx = out s) (r3 : t.regs.rcx = offset q) (r4 : t.regs.r8 = word q.count) (r5 : t.regs.r9 = cursor (out s) q) (r6 : t.regs.r10 = word (room q)) (r7 : t.regs.r11 = q.token) :
    ∃ u, Part r b s q copyPath t u ∧ Live s u (if room q < 32 then b+271 else b+197) ∧ u.mem = configured b s q ∧ u.regs.rdi = ptr s ∧ u.regs.rdx = out s ∧ u.regs.r8 = word q.count ∧ u.regs.r9 = cursor (out s) q ∧ u.regs.r11 = q.token ∧ u.regs.rsi = header q := by
  obtain ⟨x,move,d',m,g0,g2,g4,g5,g6,g7,addr⟩ :=
    moveAddress e d mem h nz r0 r1 r2 r3 r4 r5 r6 r7
  obtain ⟨u,phase,rest⟩ := setPhase e d' m h nz v g0 g2 g4 g5 g6 g7 addr
  refine ⟨u,?_,rest⟩
  unfold Part
  rw [show copyPath = movePath ++ phasePath from rfl,List.map_append]
  exact Segment.append move phase

end Libp2p.OnAccepted.X86_64
