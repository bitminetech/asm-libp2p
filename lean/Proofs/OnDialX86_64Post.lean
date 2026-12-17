import Proofs.OnDialX86_64Small
import Proofs.HeapAllocX86_64Start
import Proofs.OnDialX86_64Loop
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





theorem copyRun (e : Boundary r b s q) (nz : offset q ≠ 0)
    (k : Nat) (hk : k ≤ q.idLen) (d : Live s t (b+200)) (mem : t.mem = m)
    (h : Stable (Rest s q) (ins s) m) (r0 : t.regs.rdi = ptr s) (r1 : t.regs.rsi = arg s) (r2 : t.regs.rdx = out s) (r4 : t.regs.r8 = word q.count) (r5 : t.regs.r9 = cursor (out s) q) (r6 : t.regs.r10 = word (room q)) (rowPtr : t.regs.rcx = row (ptr s) q)
    (count : t.regs.rax = word k) :
    ∃ u, Chain r b s q t u (copying k) ∧ Live s u (b+222) ∧
      u.mem = copyID Mem.write (ptr s) q k m ∧ u.regs.rdi = ptr s ∧ u.regs.rsi = arg s ∧ u.regs.rdx = out s ∧ u.regs.r8 = word q.count ∧ u.regs.r9 = cursor (out s) q ∧ u.regs.r10 = word (room q) ∧ u.regs.rcx = row (ptr s) q := by
  induction k generalizing t m with
  | zero =>
    obtain ⟨u,run,l,val,rest⟩ := stopLoop e d mem h r0 r1 r2 r4 r5 r6 rowPtr count
    exact ⟨u,⟨u,run,rfl⟩,l,val,rest⟩
  | succ k ih =>
    obtain ⟨u,run,l,val,g0,g1,g2,g4,g5,g6,gowPtg,next⟩ :=
      copyOne e d mem h r0 r1 r2 r4 r5 r6 rowPtr nz k hk count
    obtain ⟨v,chain,rest⟩ := ih (by omega) l val (writeID e nz h k hk) g0 g1 g2 g4 g5 g6 gowPtg next
    exact ⟨v,⟨u,run,chain⟩,rest⟩

theorem join {x : Cpu} {xs ys : List Block}
    (l : Chain r b s q t u xs) (d : Chain r b s q u x ys) :
    Chain r b s q t x (xs ++ ys) := by
  induction xs generalizing t with
  | nil => change t = u at l; subst t; exact d
  | cons k xs ih =>
    obtain ⟨z,a,g⟩ := l
    exact ⟨z,a,ih g⟩

theorem transport (e : Boundary r b s q) (d : Live s t (b+222)) (mem : t.mem = configured b s q)
    (h : Stable (Rest s q) (ins s) (configured b s q)) (r0 : t.regs.rdi = ptr s) (r1 : t.regs.rsi = arg s) (r2 : t.regs.rdx = out s) (r4 : t.regs.r8 = word q.count) (r5 : t.regs.r9 = cursor (out s) q) (r6 : t.regs.r10 = word (room q)) (rowPtr : t.regs.rcx = row (ptr s) q) :
    ∃ u, Part r b s q (checkPath) t u ∧ Live s u (if q.transport = 0 then b+252 else b+231) ∧ u.mem = configured b s q ∧ u.regs.rdi = ptr s ∧ u.regs.rsi = arg s ∧ u.regs.rdx = out s ∧ u.regs.r8 = word q.count ∧ u.regs.r9 = cursor (out s) q ∧ u.regs.r10 = word (room q) ∧ u.regs.rcx = row (ptr s) q := by
  have regs := d.regs
  unfold Kept at regs
  have im := loaded e (allChanges h)
  have mode := (eventRead e h 112 (by decide)).trans e.fields.transport
  have rd := e.eventR 112 (by decide)
  have ca : canonical (b+252#64) = true := e.cTcp

  simp [row,word,read,write,ptr,arg,out,link,BitVec.add_assoc] at im mode rd r0 r1 r2 r4 r5 r6 rowPtr ca
  let path := checkPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (if q.transport = 0 then b+252 else b+231) ∧ (roll t path).mem = configured b s q ∧ (roll t path).regs.rdi = ptr s ∧ (roll t path).regs.rsi = arg s ∧ (roll t path).regs.rdx = out s ∧ (roll t path).regs.r8 = word q.count ∧ (roll t path).regs.r9 = cursor (out s) q ∧ (roll t path).regs.r10 = word (room q) ∧ (roll t path).regs.rcx = row (ptr s) q := by
    by_cases z : q.transport = 0#64 <;> simp [path,checkPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      im,mode,rd,r0,r1,r2,r4,r5,r6,rowPtr,ca,row,z,
      event,eventAt,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,out,link,word]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part AtIndex
  rw [← show trace t (checkPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)

theorem markPending (e : Boundary r b s q) (d : Live s t (b+231)) (mem : t.mem = configured b s q)
    (h : Stable (Rest s q) (ins s) (configured b s q)) (nz : offset q ≠ 0)
    (r1 : t.regs.rsi = arg s) (rowPtr : t.regs.rcx = row (ptr s) q) :
    ∃ u, Part r b s q (quicPath) t u ∧ Live s u (b+378) ∧ u.mem = pending write (ptr s) q (configured b s q) := by
  have regs := d.regs
  unfold Kept at regs
  have im := loaded e (allChanges h)
  have w0 := (rowRights e nz 8 (by decide)).2
  have h0 := writeRow e nz h 8 (by decide) 3073
  have i0 := loaded e (allChanges h0)
  have socket := (eventRead e h0 120 (by decide)).trans e.fields.socket
  have rd := e.eventR 120 (by decide)
  have w1 := (rowRights e nz 1672 (by decide)).2
  have h1 := writeRow e nz h0 1672 (by decide) q.socket
  have last := loaded e (allChanges h1)
  have ca : canonical (b+378#64) = true := e.cExit

  simp [row,word,read,write,ptr,arg,out,link,BitVec.add_assoc] at im rd r1 rowPtr w0 i0 socket w1 last ca
  let path := quicPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (b+378) ∧ (roll t path).mem = pending write (ptr s) q (configured b s q) := by
    simp [path,quicPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      im,rd,r1,rowPtr,w0,i0,socket,w1,last,ca,row,pending,
      event,eventAt,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,out,link,word]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part AtIndex
  rw [← show trace t (quicPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)


theorem pendingSafe (e : Boundary r b s q) (nz : offset q ≠ 0)
    (h : Stable (Rest s q) (ins s) m) :
    Stable (Rest s q) (ins s) (pending write (ptr s) q m) :=
  writeRow e nz (writeRow e nz h 8 (by decide) 3073) 1672 (by decide) q.socket

end Libp2p.OnDial.X86_64
