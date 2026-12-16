import Proofs.StreamNewX86_64Owner
import Proofs.StreamNewX86_64Ready
namespace Libp2p.StreamNew.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 7500000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)

def putFieldsPath : List (Fin 69) := [34,35,36,37,38,39,40]

theorem putFields (e : Boundary r b s q) (d : Live s t (b+156))
    (mem : t.mem = m) (nz : slot q ≠ 0) (f0 : Ready s q m)
    (x : t.regs.rdi = ptr s)
    (y : t.regs.rsi = arg s)
    (z : t.regs.rax = slot q)
    (row : t.regs.rdx = ptr s+slot q)
    (c : t.regs.r8 = ptr s+conn q)
    (v : t.regs.rcx = word q.owner) :
    ∃ u, Part r b s q (putFieldsPath) t u ∧ Live s u (b+184) ∧ u.mem = write (write (write (write (m) (ptr s+slot q+8) (word q.owner)) (ptr s+slot q+16) (q.wire)) (ptr s+slot q+24) (q.flags)) (ptr s+slot q+56) (q.peer) ∧
      Ready s q (write (write (write (write (m) (ptr s+slot q+8) (word q.owner)) (ptr s+slot q+16) (q.wire)) (ptr s+slot q+24) (q.flags)) (ptr s+slot q+56) (q.peer)) ∧
      u.regs.rdi = ptr s ∧
      u.regs.rax = slot q ∧
      u.regs.rdx = ptr s+slot q ∧
      u.regs.r8 = ptr s+conn q := by
  have regs := d.regs
  unfold Kept at regs
  have h0 := f0
  have im0 := loaded e (allChanges h0.st)
  have g0 := (rowGrant e nz 8 (by decide)).2
  have h1 := h0.store e nz 8 (by decide) (word q.owner)
  have im1 := loaded e (allChanges h1.st)
  have g1 := (rowGrant e nz 16 (by decide)).2
  have r1 := e.timeR
  have a1 := (readArg e h1.st 8 (by decide)).trans e.fields.wire
  have h2 := h1.store e nz 16 (by decide) (q.wire)
  have im2 := loaded e (allChanges h2.st)
  have g2 := (rowGrant e nz 24 (by decide)).2
  have r2 := e.localR
  have a2 := (readArg e h2.st 16 (by decide)).trans e.fields.flags
  have h3 := h2.store e nz 24 (by decide) (q.flags)
  have im3 := loaded e (allChanges h3.st)
  have g3 := (rowGrant e nz 56 (by decide)).2
  have r3 := (ownerGrant e 16 (by decide)).1
  have a3 := (h3.ownerRead e 16 (by decide)).trans e.fields.peer
  have h4 := h3.store e nz 56 (by decide) (q.peer)
  have final := h4
  simp [word,read,write,ptr,arg,out,link,BitVec.add_assoc] at x y z row c v im0 g0 im1 g1 r1 a1 im2 g2 r2 a2 im3 g3 r3 a3 final
  let path := putFieldsPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (b+184) ∧ (roll t path).mem = write (write (write (write (m) (ptr s+slot q+8) (word q.owner)) (ptr s+slot q+16) (q.wire)) (ptr s+slot q+24) (q.flags)) (ptr s+slot q+56) (q.peer) ∧
      Ready s q (write (write (write (write (m) (ptr s+slot q+8) (word q.owner)) (ptr s+slot q+16) (q.wire)) (ptr s+slot q+24) (q.flags)) (ptr s+slot q+56) (q.peer)) ∧
      (roll t path).regs.rdi = ptr s ∧
      (roll t path).regs.rax = slot q ∧
      (roll t path).regs.rdx = ptr s+slot q ∧
      (roll t path).regs.r8 = ptr s+conn q := by
    simp [path,putFieldsPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      x,y,z,row,c,v,im0,g0,im1,g1,r1,a1,im2,g2,r2,a2,im3,g3,r3,a3,final,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (putFieldsPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)

def putWindowsPath : List (Fin 69) := [41,42,43,44,45,46,47]

theorem putWindows (e : Boundary r b s q) (d : Live s t (b+184))
    (mem : t.mem = m) (nz : slot q ≠ 0) (f0 : Ready s q m)
    (x : t.regs.rdi = ptr s)
    (z : t.regs.rax = slot q)
    (row : t.regs.rdx = ptr s+slot q)
    (c : t.regs.r8 = ptr s+conn q) :
    ∃ u, Part r b s q (putWindowsPath) t u ∧ Live s u (b+235) ∧ u.mem = write (write (write (write (write (write (m) (ptr s+slot q+64) (262144)) (ptr s+slot q+72) (262144)) (ptr s+slot q+88) (-1)) (ptr s+slot q+96) (-1)) (ptr s+slot q+120) (-1)) (ptr s+slot q+112) (q.head) ∧
      Ready s q (write (write (write (write (write (write (m) (ptr s+slot q+64) (262144)) (ptr s+slot q+72) (262144)) (ptr s+slot q+88) (-1)) (ptr s+slot q+96) (-1)) (ptr s+slot q+120) (-1)) (ptr s+slot q+112) (q.head)) ∧
      u.regs.rdi = ptr s ∧
      u.regs.rax = slot q ∧
      u.regs.r8 = ptr s+conn q ∧
      u.regs.rcx = q.head := by
  have regs := d.regs
  unfold Kept at regs
  have h4 := f0
  have im4 := loaded e (allChanges h4.st)
  have g4 := (rowGrant e nz 64 (by decide)).2
  have h5 := h4.store e nz 64 (by decide) (262144)
  have im5 := loaded e (allChanges h5.st)
  have g5 := (rowGrant e nz 72 (by decide)).2
  have h6 := h5.store e nz 72 (by decide) (262144)
  have im6 := loaded e (allChanges h6.st)
  have g6 := (rowGrant e nz 88 (by decide)).2
  have h7 := h6.store e nz 88 (by decide) (-1)
  have im7 := loaded e (allChanges h7.st)
  have g7 := (rowGrant e nz 96 (by decide)).2
  have h8 := h7.store e nz 96 (by decide) (-1)
  have im8 := loaded e (allChanges h8.st)
  have g8 := (rowGrant e nz 120 (by decide)).2
  have h9 := h8.store e nz 120 (by decide) (-1)
  have im9 := loaded e (allChanges h9.st)
  have g9 := (rowGrant e nz 112 (by decide)).2
  have r9 := (ownerGrant e 1520 (by decide)).1
  have a9 := (h9.ownerRead e 1520 (by decide)).trans e.fields.head
  have h10 := h9.store e nz 112 (by decide) (q.head)
  have final := h10
  simp [word,read,write,ptr,arg,out,link,BitVec.add_assoc] at x z row c im4 g4 im5 g5 im6 g6 im7 g7 im8 g8 im9 g9 r9 a9 final
  let path := putWindowsPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (b+235) ∧ (roll t path).mem = write (write (write (write (write (write (m) (ptr s+slot q+64) (262144)) (ptr s+slot q+72) (262144)) (ptr s+slot q+88) (-1)) (ptr s+slot q+96) (-1)) (ptr s+slot q+120) (-1)) (ptr s+slot q+112) (q.head) ∧
      Ready s q (write (write (write (write (write (write (m) (ptr s+slot q+64) (262144)) (ptr s+slot q+72) (262144)) (ptr s+slot q+88) (-1)) (ptr s+slot q+96) (-1)) (ptr s+slot q+120) (-1)) (ptr s+slot q+112) (q.head)) ∧
      (roll t path).regs.rdi = ptr s ∧
      (roll t path).regs.rax = slot q ∧
      (roll t path).regs.r8 = ptr s+conn q ∧
      (roll t path).regs.rcx = q.head := by
    simp [path,putWindowsPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      x,z,row,c,im4,g4,im5,g5,im6,g6,im7,g7,im8,g8,im9,g9,r9,a9,final,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (putWindowsPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)


end Libp2p.StreamNew.X86_64
