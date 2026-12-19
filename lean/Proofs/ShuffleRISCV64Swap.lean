import Proofs.ShuffleRISCV64Load

noncomputable section
namespace Libp2p.Shuffle.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort

variable {b : Word} {d r f : Relocation} {s t : CPU} {m a : Machine}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000

variable {q : Layout}

theorem cellPlace (g : q.Valid) (area : RAMWindow q.dataPtr 262144)
    {i : Nat} (hi : i < q.count) :
    RAMWindow (q.addr i) 4 ∧ (q.addr i).toNat % 4 = 0 := by
  constructor
  · rw [g.shift hi]
    exact area.offset (by have := g.fit; omega) (by decide)
  · rw [g.indexEq hi];have := g.aligned;omega

theorem allowCell (g : q.Valid) (acc : q.Access t.mem) (area : RAMWindow q.dataPtr 262144)
    {i : Nat} (hi : i < q.count) :
    RandomBlock.RISCV64.Allowed t (.read (q.addr i) .word) ∧
    RandomBlock.RISCV64.Allowed t (.write (q.addr i) .word) := by
  have pair := cellPlace g area hi
  exact ⟨⟨pair,(Bool.and_eq_true _ _).mpr ⟨beq_iff_eq.mpr pair.2,acc.readCell g hi⟩⟩,
    ⟨pair,(Bool.and_eq_true _ _).mpr ⟨beq_iff_eq.mpr pair.2,acc.writeCell g hi⟩⟩⟩

theorem narrow (v : Peer) : (v.signExtend 64).setWidth 32 = v := narrow_sign v

theorem exchangePair (pc23 : t.pc = b+56) (board : ScalarBoard m) (view : StateAgrees m t)
    (code : Text b d t)
    (g : q.Valid) (acc : q.Access t.mem) (area : RAMWindow q.dataPtr 262144)
    (text : q.wrapper = ⟨b,84⟩)
    {p k : Nat} (hp : p < q.count) (hk : k < q.count)
    (adr23 : t.reg 5 = q.addr p)
    (end23 : t.reg 28 = q.addr k) :
    ∃ v a, Segment b d (q.plan p k) 23 t m 28 v a ∧
      v.pc = b+20 ∧
      v.mem = swap q t.mem p k ∧
      v.reg 2 = t.reg 2 ∧ v.reg 6 = t.reg 6 ∧ preserved t v := by
  have seg23 : Segment b d (q.plan p k) 23 t m 23 t m := .start
  obtain ⟨a24,f23⟩ := fetch_step (q := (q.plan p k)) (t := t) code (by intro _ _;rfl)
    (board.of_system seg23.system) (seg23.view view) 23 (by decide) pc23 (by
      change [Access.read (t.reg 5+0#64) .word] = _
      rw [adr23,BitVec.add_zero];rfl) (by
      intro a ha
      obtain rfl := List.mem_singleton.mp ha
      exact (allowCell g acc area hp).1)
  obtain ⟨s24,step23⟩ : ∃ v, v = retire d 23 t := ⟨_,rfl⟩
  have seg24 : Segment b d (q.plan p k) 23 t m 24 s24 a24 := by rw [step23]; exact .snoc seg23 f23
  have ef23 := step23.trans (effect23 d t)
  have pc24 : s24.pc = b+60 := by simp [ef23,pc23,BitVec.add_assoc,show t.reg 0#5 = 0#64 from reg_zero t]
  have mem24 : s24.mem = t.mem := by simp [ef23,show t.reg 0#5 = 0#64 from reg_zero t]
  have adr24 : s24.reg 5 = q.addr p := by simp [ef23];exact adr23
  have end24 : s24.reg 28 = q.addr k := by simp [ef23];exact end23
  have lo24 : s24.reg 29 = (q.items t.mem p).signExtend 64 := by
    rw [ef23,adr23];simp [Layout.items]
  obtain ⟨a25,f24⟩ := fetch_step (q := (q.plan p k)) (t := s24) code (by intro p _;rw [mem24])
    (board.of_system seg24.system) (seg24.view view) 24 (by decide) pc24 (by
      change [Access.read (s24.reg 28+0#64) .word] = _
      rw [end24,BitVec.add_zero];rfl) (by
      intro a ha
      obtain rfl := List.mem_singleton.mp ha
      rw [mem24]
      exact (allowCell g acc area hk).1)
  obtain ⟨s25,step24⟩ : ∃ v, v = retire d 24 s24 := ⟨_,rfl⟩
  have seg25 : Segment b d (q.plan p k) 23 t m 25 s25 a25 := by rw [step24]; exact .snoc seg24 f24
  have ef24 := step24.trans (effect24 d s24)
  have pc25 : s25.pc = b+64 := by simp [ef24,pc24,BitVec.add_assoc,show t.reg 0#5 = 0#64 from reg_zero t]
  have mem25 : s25.mem = t.mem := by simp [ef24,show t.reg 0#5 = 0#64 from reg_zero t,mem24]
  have adr25 : s25.reg 5 = q.addr p := by simp [ef24];exact adr24
  have end25 : s25.reg 28 = q.addr k := by simp [ef24];exact end24
  have hi25 : s25.reg 30 = (q.items t.mem k).signExtend 64 := by
    rw [ef24,end24,mem24];simp [Layout.items]
  have lo25 : s25.reg 29 = (q.items t.mem p).signExtend 64 := by simp [ef24];exact lo24
  obtain ⟨a26,f25⟩ := fetch_step (q := (q.plan p k)) (t := s25) code (by intro p _;rw [mem25])
    (board.of_system seg25.system) (seg25.view view) 25 (by decide) pc25 (by
      change [Access.write (s25.reg 5+0#64) .word] = _
      rw [adr25,BitVec.add_zero];rfl) (by
      intro a ha
      obtain rfl := List.mem_singleton.mp ha
      rw [mem25]
      exact (allowCell g acc area hp).2)
  obtain ⟨s26,step25⟩ : ∃ v, v = retire d 25 s25 := ⟨_,rfl⟩
  have seg26 : Segment b d (q.plan p k) 23 t m 26 s26 a26 := by rw [step25]; exact .snoc seg25 f25
  have ef25 := step25.trans (effect25 d s25)
  have pc26 : s26.pc = b+68 := by simp [ef25,pc25,BitVec.add_assoc,show t.reg 0#5 = 0#64 from reg_zero t]
  have end26 : s26.reg 28 = q.addr k := by simp [ef25];exact end25
  have lo26 : s26.reg 29 = (q.items t.mem p).signExtend 64 := by simp [ef25];exact lo25
  have store25 : s26.mem = s25.mem.write32 (q.addr p) (q.items t.mem k) := by
    rw [ef25,memory_write,adr25,hi25]
    simp [narrow]
  have ch26 : Delta q.Active t.mem s26.mem := by
    rw [store25,mem25];exact  (Delta.refl _ _).put g hp _
  have cells26 : TextFrame b t s26 := by
    have h := (ch26.mono (Q := q.Writes) (fun _ a => .inr (.inr a))).outer g
    rw [text] at h;exact h
  obtain ⟨a27,f26⟩ := fetch_step (q := (q.plan p k)) (t := s26) code (by intro p hp; exact cells26 p hp)
    (board.of_system seg26.system) (seg26.view view) 26 (by decide) pc26 (by
      change [Access.write (s26.reg 28+0#64) .word] = _
      rw [end26,BitVec.add_zero];rfl) (by
      intro a ha
      obtain rfl := List.mem_singleton.mp ha
      exact (allowCell g (ch26.pass acc) area hk).2)
  obtain ⟨s27,step26⟩ : ∃ v, v = retire d 26 s26 := ⟨_,rfl⟩
  have seg27 : Segment b d (q.plan p k) 23 t m 27 s27 a27 := by rw [step26]; exact .snoc seg26 f26
  have ef26 := step26.trans (effect26 d s26)
  have pc27 : s27.pc = b+72 := by simp [ef26,pc26,BitVec.add_assoc,show t.reg 0#5 = 0#64 from reg_zero t]
  have store26 : s27.mem = s26.mem.write32 (q.addr k) (q.items t.mem p) := by
    rw [ef26,memory_write,end26,lo26]
    simp [narrow]
  have ch27 : Delta q.Active t.mem s27.mem := by
    rw [store26];exact ch26.put g hk _
  have cells27 : TextFrame b t s27 := by
    have h := (ch27.mono (Q := q.Writes) (fun _ a => .inr (.inr a))).outer g
    rw [text] at h;exact h
  obtain ⟨a28,f27⟩ := fetch_step (q := (q.plan p k)) (t := s27) code (by intro p hp; exact cells27 p hp)
    (board.of_system seg27.system) (seg27.view view) 27 (by decide) pc27 rfl (by intro _ h;cases h)
  obtain ⟨s28,step27⟩ : ∃ v, v = retire d 27 s27 := ⟨_,rfl⟩
  have seg28 : Segment b d (q.plan p k) 23 t m 28 s28 a28 := by rw [step27]; exact .snoc seg27 f27
  have ef27 := step27.trans (effect27 d s27)
  have regs (i : Reg) : s28.reg i = s25.reg i := by
    rw [ef27,branchReg,ef26,reg_write,reg_advance,ef25,reg_write,reg_advance]
  have final : s28.mem = s27.mem := by rw [ef27,branchMem]
  refine ⟨s28,a28,seg28,?_,?_,?_,?_,?_⟩
  · simp [ef27,pc27,BitVec.add_assoc]
  · exact final.trans (store26.trans (by rw [store25,mem25];rfl))
  · simp [regs,ef24,ef23]
  · simp [regs,ef24,ef23]
  · constructor
    · simp [savedRegisters,regs,ef24,ef23]
    · intro reg hg
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with h|h|h|h|h|h <;> subst reg <;> simp [regs,ef24,ef23]

end Libp2p.Shuffle.RISCV64
