import Proofs.ConnOutX86_64Prepare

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

set_option maxHeartbeats 500000

def seq (d : Val) (t : Cpu) : List (Fin 26) → Cpu
  | [] => t
  | j::js => seq d (effectWith d j t) js

theorem seq_back (t : Cpu) (xs : List (Fin 26)) : seq back t xs = roll t xs := by
  induction xs generalizing t with
  | nil => rfl
  | cons j js ih => exact ih _

def cycleTrace (b : Val) (s : Cpu) (q : Request) (i : Nat) : List Observation :=
  [⟨b+82,3,none,none⟩,⟨b+85,2,none,none⟩,⟨b+87,5,some (address (frame s+24) i,1),none⟩,
   ⟨b+92,4,none,some (address (dest s.regs.rdi q) i,1)⟩,⟨b+96,4,none,none⟩,⟨b+100,2,none,none⟩]

theorem locatedCopy (e : Boundary r b s q) (f : fits q) {i : Nat} (hi : i < q.message.total)
    (a : Cursor b s t q i) :
    Located b t [18,19,20,21,22,23] := by
  have limit := (size e.valid).2
  have im := loaded e (mainStable e.valid a.writes) (fun _ => ordinary e.valid)
  have src : stackByte s (address (frame s+24) i) :=
    .inl (asRegion.mp (subrange 24 (by decide : 24+136 ≤ 168) (atAddr _ (by omega))))
  have dst : updates s q (address (dest s.regs.rdi q) i) :=
    ⟨f,.inr (.inr (asRegion.mp (atAddr _ hi)))⟩
  have rd := (byteRW e _ (.inl src)).1
  have wr := (byteRW e _ (.inr (inside e.valid dst))).2
  have val := fromStage e a.writes i hi
  have wh := byteStable a.writes (.inr dst) (payload q i)
  have im' := loaded e (mainStable e.valid wh) (fun _ => ordinary e.valid)
  have ne : BitVec.ofNat 64 i ≠ BitVec.ofNat 64 q.message.total := by
    intro eq
    have h := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
      Nat.mod_eq_of_lt (by omega : q.message.total < 2^64)] at h
    omega
  have lp : canonical (b+82#64) = true := canon e 82 (by decide)
  have inc : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i+1) := (BitVec.ofNat_add ..).symm
  have inp := a.input
  have out := a.output
  simp [address,BitVec.add_assoc] at val im' wh inp out
  simp [Located,offsets,effect,effectWith,cmp,branch,Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,
        Value.writeView,BitVec.add_assoc,Cpu.setRipChecked,a.pc,a.live,im,im',zeroCompare,ne,
        inp,out,a.idx,a.count,lp,inc,val]
theorem recordCopy (e : Boundary r b s q) (f : fits q) {i : Nat} (hi : i < q.message.total)
    (a : Cursor b s t q i) :
    trace t [18,19,20,21,22,23] = cycleTrace b s q i := by
  have limit := (size e.valid).2
  have im := loaded e (mainStable e.valid a.writes) (fun _ => ordinary e.valid)
  have src : stackByte s (address (frame s+24) i) :=
    .inl (asRegion.mp (subrange 24 (by decide : 24+136 ≤ 168) (atAddr _ (by omega))))
  have dst : updates s q (address (dest s.regs.rdi q) i) :=
    ⟨f,.inr (.inr (asRegion.mp (atAddr _ hi)))⟩
  have rd := (byteRW e _ (.inl src)).1
  have wr := (byteRW e _ (.inr (inside e.valid dst))).2
  have val := fromStage e a.writes i hi
  have wh := byteStable a.writes (.inr dst) (payload q i)
  have im' := loaded e (mainStable e.valid wh) (fun _ => ordinary e.valid)
  have ne : BitVec.ofNat 64 i ≠ BitVec.ofNat 64 q.message.total := by
    intro eq
    have h := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
      Nat.mod_eq_of_lt (by omega : q.message.total < 2^64)] at h
    omega
  have lp : canonical (b+82#64) = true := canon e 82 (by decide)
  have inc : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i+1) := (BitVec.ofNat_add ..).symm
  have inp := a.input
  have out := a.output
  simp [address,BitVec.add_assoc] at val im' wh inp out
  simp [cycleTrace,trace,effect,effectWith,cmp,branch,observationAt,instructions,sites,
        Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,Value.writeView,BitVec.add_assoc,Cpu.setRipChecked,
        a.pc,zeroCompare,ne,inp,out,a.idx,a.count,address]
theorem moveCopy (e : Boundary r b s q) (f : fits q) {i : Nat} (hi : i < q.message.total)
    (a : Cursor b s t q i) :
    ∀ d : Val, 102#64 + d = 82#64 →
    Cursor b s (seq d t [18,19,20,21,22,23]) q (i+1) ∧ (seq d t [18,19,20,21,22,23]).mem =
      t.mem.write (address (dest s.regs.rdi q) i) (payload q i) := by
  intro d eq
  have limit := (size e.valid).2
  have im := loaded e (mainStable e.valid a.writes) (fun _ => ordinary e.valid)
  have src : stackByte s (address (frame s+24) i) :=
    .inl (asRegion.mp (subrange 24 (by decide : 24+136 ≤ 168) (atAddr _ (by omega))))
  have dst : updates s q (address (dest s.regs.rdi q) i) :=
    ⟨f,.inr (.inr (asRegion.mp (atAddr _ hi)))⟩
  have rd := (byteRW e _ (.inl src)).1
  have wr := (byteRW e _ (.inr (inside e.valid dst))).2
  have val := fromStage e a.writes i hi
  have wh := byteStable a.writes (.inr dst) (payload q i)
  have im' := loaded e (mainStable e.valid wh) (fun _ => ordinary e.valid)
  have ne : BitVec.ofNat 64 i ≠ BitVec.ofNat 64 q.message.total := by
    intro eq
    have h := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
      Nat.mod_eq_of_lt (by omega : q.message.total < 2^64)] at h
    omega
  have lp : canonical (b+82#64) = true := canon e 82 (by decide)
  have inc : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i+1) := (BitVec.ofNat_add ..).symm
  have inp := a.input
  have out := a.output
  simp [address,BitVec.add_assoc] at val im' wh inp out
  constructor
  all_goals try apply Cursor.mk
  all_goals try apply Fixed.mk
  all_goals simp [seq,effectWith,cmp,branch,Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,
      Value.writeView,BitVec.add_assoc,Cpu.setRipChecked,a.pc,a.live,im,im',zeroCompare,ne,
      a.result,inp,out,a.idx,a.count,a.stack,lp,eq,inc,address,val]
  all_goals first | exact a.regs | exact wh
theorem backEq : 102#64 + back = 82#64 := by decide +kernel

theorem stepCopy (e : Boundary r b s q) (f : fits q) {i : Nat} (hi : i < q.message.total)
    (a : Cursor b s t q i) :
    ∃ u, Segment r b t (cycleTrace b s q i) u ∧ Cursor b s u q (i+1) ∧
      u.mem = t.mem.write (address (dest s.regs.rdi q) i) (payload q i) := by
  have limit := (size e.valid).2
  have im := loaded e (mainStable e.valid a.writes) (fun _ => ordinary e.valid)
  have src : stackByte s (address (frame s+24) i) :=
    .inl (asRegion.mp (subrange 24 (by decide : 24+136 ≤ 168) (atAddr _ (by omega))))
  have dst : updates s q (address (dest s.regs.rdi q) i) :=
    ⟨f,.inr (.inr (asRegion.mp (atAddr _ hi)))⟩
  have rd := (byteRW e _ (.inl src)).1
  have wr := (byteRW e _ (.inr (inside e.valid dst))).2
  have loc := locatedCopy e f hi a
  have recd := recordCopy e f hi a
  have run := loc.run e.code (by rw [recd];simp [cycleTrace,permits];exact ⟨rd,wr⟩)
  refine ⟨_,recd ▸ run,?_⟩
  rw [← seq_back]
  exact moveCopy e f hi a back backEq

theorem copy (e : Boundary r b s q) (f : fits q)
    (i n : Nat) (len : i+n = q.message.total) (a : Cursor b s t q i) :
    ∃ u, Segment r b t (copying b (frame s+24) (dest s.regs.rdi q) i n) u ∧
      Fixed s u ∧ u.rip = b+102 ∧ u.regs.rax = status q ∧
      u.mem = emit Mem.write (dest s.regs.rdi q) q i t.mem n := by
  induction n generalizing t i with
  | succ n ih =>
    obtain ⟨u,head,c,mem⟩ := stepCopy e f (by omega) a
    obtain ⟨v,tail,d,pc,x,m⟩ := ih (i+1) (by omega) c
    rw [copying]
    exact ⟨v,head.append tail,d,pc,x,by rw [m,mem,emit]⟩
  | zero =>
    have im := loaded e (mainStable e.valid a.writes) (fun _ => ordinary e.valid)
    let path : List (Fin 26) := [18,19]
    have lp : canonical (b+102#64) = true := canon e 102 (by decide)
    have proof : Located b t path ∧ trace t path = copying b (frame s+24) (dest s.regs.rdi q) i 0 ∧
        Fixed s (roll t path) ∧ (roll t path).rip = b+102 ∧ (roll t path).regs.rax = status q ∧
        (roll t path).mem = t.mem := by
      refine ⟨?_,?_,?_,?_,?_,?_⟩
      all_goals try apply Fixed.mk
      all_goals simp [path,copying,roll,trace,Located,offsets,effect,effectWith,cmp,branch,
        observationAt,instructions,sites,Cpu.setFlags,Cpu.setRip,BitVec.add_assoc,Cpu.setRipChecked,
        a.pc,a.live,im,zeroCompare,a.result,a.idx,a.count,a.stack,lp,show i = q.message.total by omega]
      exact a.regs
    have run := proof.1.run e.code (by rw [proof.2.1];simp [copying,permits])
    exact ⟨_,proof.2.1 ▸ run,proof.2.2⟩

end Libp2p.ConnOut.X86_64
