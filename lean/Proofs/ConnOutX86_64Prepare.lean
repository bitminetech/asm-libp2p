import Proofs.ConnOutX86_64Writes

namespace Libp2p.ConnOut.X86_64
open X86 hiding Region
open MsPut.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}

set_option maxHeartbeats 1300000
theorem zeroCompare (a b : Val) (f : Flags) :
    Cc.eval .e (Flags.sub .q a b f) = decide (a = b) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult,
    ShellSize.X86_64.trunc_quad]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq, BitVec.sub_eq_iff_eq_add]
  change a = 0#64 + b ↔ a = b
  rw [BitVec.zero_add]


structure Cursor (b : Val) (s t : Cpu) (q : Request) (i : Nat) : Prop extends Fixed s t where
  pc : t.rip = b+82
  writes : Stable (delta s q) (pending b s q) t.mem
  result : t.regs.rax = status q
  input : t.regs.rsi = frame s+24
  idx : t.regs.rdx = BitVec.ofNat 64 i
  count : t.regs.rcx = BitVec.ofNat 64 q.message.total
  output : t.regs.r9 = dest s.regs.rdi q

structure Done (b : Val) (s t : Cpu) (q : Request) : Prop extends Fixed s t where
  pc : t.rip = b+102
  memory : t.mem = expected b s q
  result : t.regs.rax = status q

theorem nz (x : Val) (k : Bool) (f : Flags) :
    Cc.eval .ne (Flags.logic .q x k f) = !(x == 0#64) := by
  simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,ShellSize.X86_64.trunc_quad]

theorem setup (e : Boundary r b s q) (a : Resume b s t q) (f : fits q) :
    ∃ u, Segment r b t (branchTrace b ++ prepare b s) u ∧ Cursor b s u q 0 ∧ u.mem = booked b s q := by
  have h : Stable (delta s q) (pending b s q) t.mem := a.memory.symm ▸ altered e.valid s
  have im := loaded e (mainStable e.valid h) (fun _ => ordinary e.valid)
  have g := unchanged e h 0 (by decide) (by decide)
  simp [address] at g
  have w1 := g.trans (getConn e.valid s b)
  have w2 : t.mem.readSize .q (frame s+8) = BitVec.ofNat 64 q.used := a.memory.symm ▸ offsetWord e.valid b s f
  have w3 : t.mem.readSize .q (frame s+16) = BitVec.ofNat 64 q.message.total := a.memory.symm ▸ sizeWord e
  have zero := a.result.trans (success e.valid f)
  let path : List (Fin 26) := [9,10,11,12,13,14,15,16,17]
  have proof : Located b t path ∧ trace t path = branchTrace b ++ prepare b s ∧
      Cursor b s (roll t path) q 0 := by
    refine ⟨?_,?_,?_⟩
    all_goals try apply Cursor.mk
    all_goals try apply Fixed.mk
    all_goals simp [path,branchTrace,prepare,roll,trace,Located,offsets,effect,effectWith,
      store,load,observationAt,instructions,sites,Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,
      Value.writeView,Cpu.undefBit,BitVec.add_assoc,branch,Cpu.setRipChecked,nz,zero,a.pc,
      a.stack,a.live,im,success e.valid f,show Value.trunc .d 0#64 = 0#64 from by decide,
      dest,show t.mem.readSize .q (frame s+8#64) = _ from w2,
      show t.mem.readSize .q (frame s+16#64) = _ from w3,w1]
    all_goals first | exact a.regs | exact h
  have run := proof.1.run e.code (by
    rw [proof.2.1];simp [branchTrace,prepare,permits]
    exact ⟨(topRW e).1,(stackRW e 8 (by decide)).1,(stackRW e 16 (by decide)).1⟩)
  refine ⟨_,proof.2.1 ▸ run,proof.2.2,?_⟩
  simp [roll,path,effect,effectWith,load,branch,Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,
    Cpu.undefBit,zero,nz,a.memory]

theorem skip (e : Boundary r b s q) (a : Resume b s t q) (f : ¬fits q) :
    ∃ u, Segment r b t (branchTrace b) u ∧ Done b s u q := by
  have h : Stable (delta s q) (pending b s q) t.mem := a.memory.symm ▸ altered e.valid s
  have im := loaded e (mainStable e.valid h) (fun _ => ordinary e.valid)
  have one := a.result.trans (full e.valid f)
  have target : canonical (b+102#64) = true := canon e 102 (by decide)
  let path : List (Fin 26) := [9,10]
  have proof : Located b t path ∧ trace t path = branchTrace b ∧ Done b s (roll t path) q := by
    have m : t.mem = expected b s q := by
      rw [a.memory,booked,expected,reference,book,rejected e.valid f]
    refine ⟨?_,?_,?_⟩
    all_goals try apply Done.mk
    all_goals try apply Fixed.mk
    all_goals simp [path,branchTrace,roll,trace,Located,offsets,effect,effectWith,
      observationAt,instructions,sites,Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,
      Value.writeView,Cpu.undefBit,BitVec.add_assoc,branch,Cpu.setRipChecked,nz,one,a.pc,
      a.stack,a.live,im,full e.valid f,target]
    all_goals first | exact a.regs | exact m
  have run := proof.1.run e.code (by rw [proof.2.1];simp [branchTrace,permits])
  exact ⟨_,proof.2.1 ▸ run,proof.2.2⟩

end Libp2p.ConnOut.X86_64
