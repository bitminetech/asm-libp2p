import Proofs.PeerEvictX86_64Memory

namespace Libp2p.PeerEvict.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights Preserved)
open VarintPut.X86_64 (Observation Region Within)
open ShellAddress.X86_64 (widened)
set_option maxRecDepth 18000
set_option maxHeartbeats 11000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t : Cpu} {q : Request} {i : Nat}

theorem nonzero (v : Valid q) (lt : i < q.count) : BitVec.ofNat 64 (i+1) ≠ 0#64 := by
  have := v.2
  unfold PeerAt.maxPeers at this
  intro h
  have z := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at z
  omega

theorem decrease (i : Nat) : BitVec.ofNat 64 (i+1) - 1#64 = BitVec.ofNat 64 i := by
  rw [BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

theorem carry (a b : Val) (f : Flags) :
    Cc.eval .b (Flags.sub .q a b f) = decide (a.toNat < b.toNat) := by
  simp [Cc.eval, Flags.sub, Flags.fromResult, Flags.subCF, Value.uval, ShellSize.X86_64.trunc_quad]

theorem zeroCompare (a b : Val) (f : Flags) :
    Cc.eval .e (Flags.sub .q a b f) = decide (a = b) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult,
    ShellSize.X86_64.trunc_quad]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq, BitVec.sub_eq_iff_eq_add]
  change a = 0#64 + b ↔ a = b
  rw [BitVec.zero_add]

theorem above (a b : Val) (f : Flags) :
    Cc.eval .a (Flags.sub .q a b f) = decide (b.toNat < a.toNat) := by
  change (! (Cc.eval .b (Flags.sub .q a b f)) && ! (Cc.eval .e (Flags.sub .q a b f))) = _
  rw [carry, zeroCompare]
  by_cases lt : a.toNat < b.toNat
  · simp [lt, Nat.not_lt_of_ge (Nat.le_of_lt lt)]
  · by_cases eq : a = b
    · simp [eq]
    · have ne : a.toNat ≠ b.toNat := fun h => eq (BitVec.eq_of_toNat_eq h)
      have gt : b.toNat < a.toNat := by omega
      simp [lt, eq, gt]


theorem stateFlag (x : BitVec 64) (f : Flags) :
    Cc.eval .ne (Flags.sub .d x 2 f) = decide (x.setWidth 32 ≠ 2#32) := by
  simp only [Cc.eval,Flags.sub,Flags.fromResult,Value.isZero,Flags.subResult,Value.trunc,Size.bits,Size.mask]
  apply Bool.eq_iff_iff.mpr
  rw [Bool.not_eq_true',← Bool.not_eq_true,beq_iff_eq,decide_eq_true_eq]
  change (¬ ((x : BitVec 64) - 2#64 &&& 4294967295#64 &&& 4294967295#64) = 0#64) ↔ _
  change (¬ Value.trunc .d (Value.trunc .d (x - 2#64)) = 0#64) ↔ _
  rw [ShellAddress.X86_64.dword, ShellAddress.X86_64.dword,
    BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),BitVec.setWidth_eq]
  bv_omega

structure Fixed (s t : Cpu) : Prop where
  live : t.ms = none
  stack : t.regs.rsp = s.regs.rsp - 8
  held : Preserved s t

structure Invariant (b : Val) (s t : Cpu) (q : Request) (n : Nat) : Prop extends Fixed s t where
  pc : t.rip = b+21
  memory : t.mem = s.mem
  shape : t.regs.rdi = s.regs.rdi
  rows : t.regs.rsi = s.regs.rsi
  peers : t.regs.rdx = s.regs.rdx
  output : t.regs.rcx = s.regs.rcx
  count : t.regs.r8 = BitVec.ofNat 64 n
  best : t.regs.r9 = number (winner q n)
  least : t.regs.r10 = expiry q (winner q n)

def pre : List (Fin 29) := [0,1,2,3]

theorem init (e : Boundary r b s q) :
    ∃ t, Segment r b s (initial b s) t ∧ Invariant b s t q q.count := by
  have loc : Located b s pre := by
    simp [pre,roll,trace,Located,offsets,effect,effectWith,store,load,observationAt,instructions,sites,
      Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,Value.writeView,Cpu.undefBit,
      ShellSize.X86_64.multiplied,widened,show Value.trunc .d 0#64 = 0#64 from by decide,
      BitVec.add_assoc,e.entry,e.live,e.codeImage]
  have recd : trace s pre = initial b s := by
    simp [pre,initial,roll,trace,Located,offsets,effect,effectWith,store,load,observationAt,instructions,sites,
      Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,Value.writeView,Cpu.undefBit,
      ShellSize.X86_64.multiplied,widened,show Value.trunc .d 0#64 = 0#64 from by decide,
      BitVec.add_assoc,e.entry]
  have run := loc.run e.code (by
    rw [recd]
    have g := e.header 1 (by decide)
    simp [initial,permits]
    exact g)
  refine ⟨_,recd ▸ run,?_⟩
  apply Invariant.mk
  · exact ⟨e.live,rfl,by simp [pre,Preserved,roll,trace,Located,offsets,effect,effectWith,store,load,observationAt,instructions,sites,
      Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,Value.writeView,Cpu.undefBit,
      ShellSize.X86_64.multiplied,widened,show Value.trunc .d 0#64 = 0#64 from by decide,
      BitVec.add_assoc]⟩
  all_goals simp [pre,roll,trace,Located,offsets,effect,effectWith,store,load,observationAt,instructions,sites,
      Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,Value.writeView,Cpu.undefBit,
      ShellSize.X86_64.multiplied,widened,show Value.trunc .d 0#64 = 0#64 from by decide,
      BitVec.add_assoc,e.entry,e.fields.2,winner_last,number,expiry]
  exact e.fields.2

end Libp2p.PeerEvict.X86_64
