import Proofs.StreamNewX86_64Index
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

theorem ownerRest (e : Boundary r b s q) (h : Stable (Rest s q) (saved s) m)
    (i : Nat) (hi : i+8 ≤ 1680) (x : Word) :
    Stable (Rest s q) (saved s) (write m (ptr s+conn q+word i) x) := by
  rw [←ownerAddr]
  have lim := ownerRange e.valid
  exact h.word (fun _ a => .inr (.inr (.inl (sub _ (fixed e.valid (by omega)) a))))

theorem nextCount (e : Boundary r b s q) (f : Ready s q m) :
    read (write m (ptr s+conn q+1520) (index q)) (ptr s+conn q+1528) = q.count := by
  refine (skipWrite ?_).trans ((f.ownerRead e 1528 (by decide)).trans e.fields.live)
  have lim := ownerRange e.valid
  change ∀ y, Region (ptr s+conn q+word 1528) 8 y → ¬Region (ptr s+conn q+word 1520) 8 y
  rw [←ownerAddr,←ownerAddr]
  exact fun y h g => apart e.valid (by omega) (fixed e.valid (by omega)) _ y g h

def follow (b : Word) (q : Request) :=
  if q.head = -1 then b+319 else b+294

theorem sentinel (x : Word) : x+1#64 = 0#64 ↔ x = 18446744073709551615#64 := by bv_omega

theorem flag (x : Val) (f : Flags) : Cc.eval .e (Flags.add .q x 1#64 f) = true ↔ x = 18446744073709551615#64 := by
  simp [Cc.eval,Flags.add,Flags.fromResult,Flags.addResult,Value.isZero,ShellSize.X86_64.trunc_quad,sentinel]

def connectPath : List (Fin 69) := [54,55,56,57,58,59]

theorem connect (e : Boundary r b s q) (d : Live s t (b+263))
    (mem : t.mem = m) (ready : Ready s q m)
    (x : t.regs.rdi = ptr s)
    (z : t.regs.rax = index q)
    (c : t.regs.r8 = ptr s+conn q)
    (v : t.regs.rcx = q.head)
    (f : t.regs.rsi = word q.streams.offset) :
    ∃ u, Part r b s q (connectPath) t u ∧ Live s u (follow b q) ∧ u.mem = (write (write m (ptr s+conn q+1520) (index q)) (ptr s+conn q+1528) (q.count+1)) ∧
      Stable (Rest s q) (saved s) (write (write m (ptr s+conn q+1520) (index q)) (ptr s+conn q+1528) (q.count+1)) ∧
      u.regs.rdi = ptr s ∧
      u.regs.rax = index q ∧
      u.regs.rcx = q.head+1 ∧
      u.regs.rsi = word q.streams.offset := by
  have regs := d.regs
  unfold Kept at regs
  have st := ready.st
  have h1 := ownerRest e st 1520 (by decide) (index q)
  have h2 := ownerRest e h1 1528 (by decide) (q.count+1)
  have g0 := (ownerGrant e 1520 (by decide)).2
  have g1 := (ownerGrant e 1528 (by decide)).1
  have g2 := (ownerGrant e 1528 (by decide)).2
  have cnt := nextCount e ready
  have i0 := loaded e (allChanges st)
  have i1 := loaded e (allChanges h1)
  have i2 := loaded e (allChanges h2)
  have can := e.c319
  simp [word,read,write,ptr,arg,out,link,BitVec.add_assoc] at x z c v f h2 g0 g1 g2 cnt i0 i1 i2 can
  let path := connectPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (follow b q) ∧ (roll t path).mem = (write (write m (ptr s+conn q+1520) (index q)) (ptr s+conn q+1528) (q.count+1)) ∧
      Stable (Rest s q) (saved s) (write (write m (ptr s+conn q+1520) (index q)) (ptr s+conn q+1528) (q.count+1)) ∧
      (roll t path).regs.rdi = ptr s ∧
      (roll t path).regs.rax = index q ∧
      (roll t path).regs.rcx = q.head+1 ∧
      (roll t path).regs.rsi = word q.streams.offset := by
    by_cases none : q.head = 18446744073709551615#64 <;> simp [path,connectPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      x,z,c,v,f,h2,g0,g1,g2,cnt,i0,i1,i2,can,follow,sentinel,none,flag,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (connectPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)


end Libp2p.StreamNew.X86_64
