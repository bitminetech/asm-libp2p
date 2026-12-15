import Proofs.IdxDelX86_64Start
namespace Libp2p.IdxDel.X86_64
open X86 hiding Region
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {m n : Mem} {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



theorem trunc_slot (v : Val) :
    Value.trunc .d v = (v.setWidth 32).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  simp [Value.trunc, Size.mask, BitVec.toNat_and, BitVec.toNat_setWidth]
  unfold ShellEntry.index
  omega

theorem read_slot (m : Mem) (p : Word) :
    Value.trunc .d (m.readSize .d p) = (read32 m p).setWidth 64 := trunc_slot _

theorem index_scale (i : Nat) : word i * 4#64 = word (i*4) := by
  rw [word,BitVec.ofNat_mul]

theorem occupied (e : Boundary r b s q) {h : Word} {i : Nat} (hi : i < q.slots) {x : Entry}
    (hx : x ∈ q.target :: q.entries)
    (data : read32 t.mem (cell s.regs.rdi i) = value x)
    (inv : Frame (b+112) s q h (word i) t) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment r b t (probeTrace b (cell s.regs.rdi i)) u ∧ Frame (b+121) s q h (word i) u ∧ u.regs.r9 = word (x.index+1) ∧ u.mem = t.mem := by
  obtain ⟨pc,live,kept,idx,key,table,stack,hole,cur⟩ := inv
  have im := loaded e st

  have ext := value_extend e.valid hx
  have nz : word (x.index+1) ≠ 0#64 := by
    have hi' := (e.valid.bounds x hx).1
    have lim := e.valid.upper
    exact fun h => Nat.succ_ne_zero x.index ((word_eq (i:=x.index+1) (j:=0) (by omega) (by decide)).mp h)
  have addr : s.regs.rdi + word i * 4#64 = cell s.regs.rdi i := by rw [cell,index_scale]
  let xs : List (Fin 64) := [30, 31, 32]
  have check : Located b t xs ∧ trace t xs = probeTrace b (cell s.regs.rdi i) ∧
      Frame (b+121) s q h (word i) (roll t xs) ∧ (roll t xs).regs.r9 = word (x.index+1) ∧ (roll t xs).mem = t.mem := by
    all_goals unfold Kept at kept
    all_goals simp [Frame,xs,roll,neFlag,zeroFlag,ShellSize.X86_64.multiplied,Kept,trace,Located,effect,effectWith,
      load,cmp,zero,shiftRight,branch,observationAt,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,BitVec.add_assoc,
      PeerEvict.X86_64.carry,OnStreamClose.X86_64.eqFlag,ShellSize.X86_64.trunc_quad,
      (show Value.trunc .d 0#64 = 0#64 by decide),pc,live,kept,idx,key,table,stack,hole,cur,im,data,addr,probeTrace,read_slot,ext,nz]
  obtain ⟨loc,tr,ready⟩ := check
  have grant : ∀ o ∈ trace t xs, permits r o := by
    rw [tr]
    simp [probeTrace,permits]
    exact e.slot i hi
  have step := loc.run e.code grant
  rw [tr] at step
  exact ⟨_,step,ready⟩

theorem empty (e : Boundary r b s q) {h : Word} {i : Nat} (hi : i < q.slots)
    (data : read32 t.mem (cell s.regs.rdi i) = 0)
    (inv : Frame (b+112) s q h (word i) t) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment r b t (probeTrace b (cell s.regs.rdi i)) u ∧ Frame (b+189) s q h (word i) u ∧ u.mem = t.mem := by
  obtain ⟨pc,live,kept,idx,key,table,stack,hole,cur⟩ := inv
  have im := loaded e st
  have ok : canonical (b+189#64) = true := e.branch 189 (by decide)
  have addr : s.regs.rdi + word i * 4#64 = cell s.regs.rdi i := by rw [cell,index_scale]
  let xs : List (Fin 64) := [30, 31, 32]
  have check : Located b t xs ∧ trace t xs = probeTrace b (cell s.regs.rdi i) ∧
      Frame (b+189) s q h (word i) (roll t xs) ∧ (roll t xs).mem = t.mem := by
    all_goals unfold Kept at kept
    all_goals simp [Frame,xs,roll,neFlag,zeroFlag,ShellSize.X86_64.multiplied,Kept,trace,Located,effect,effectWith,
      load,cmp,zero,shiftRight,branch,observationAt,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,BitVec.add_assoc,
      PeerEvict.X86_64.carry,OnStreamClose.X86_64.eqFlag,ShellSize.X86_64.trunc_quad,
      (show Value.trunc .d 0#64 = 0#64 by decide),pc,live,kept,idx,key,table,stack,hole,cur,im,data,addr,probeTrace,read_slot,ok]
  obtain ⟨loc,tr,ready⟩ := check
  have grant : ∀ o ∈ trace t xs, permits r o := by
    rw [tr]
    simp [probeTrace,permits]
    exact e.slot i hi
  have step := loc.run e.code grant
  rw [tr] at step
  exact ⟨_,step,ready⟩

end Libp2p.IdxDel.X86_64
