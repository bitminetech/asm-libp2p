import Proofs.PeerEvictX86_64Setup

namespace Libp2p.PeerEvict.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights Preserved)
open VarintPut.X86_64 (Observation Region Within)
open ShellAddress.X86_64 (widened)
set_option maxRecDepth 18000
set_option maxHeartbeats 11000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t : Cpu} {q : Request} {i : Nat}


theorem higher (x y : Val) (f : Flags) :
    Cc.eval .a (Flags.sub .q x y f) = decide (¬ x ≤ y) := by
  rw [above]
  simp [BitVec.le_def]

theorem skip (e : Boundary r b s q) (h : Invariant b s t q (i+1)) (lt : i < q.count)
    (keep : ¬ retained q i) :
    ∃ u, Segment r b t (visit b s q i) u ∧ Invariant b s u q i := by
  let path : List (Fin 29) := [4, 5, 6, 7, 8, 9, 10]
  have nz := nonzero e.valid lt
  have inc : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i+1) := (BitVec.ofNat_add ..).symm
  have g := e.reads i lt
  obtain ⟨state,exp⟩ := e.table i lt
  have lp : canonical (b+21#64) = true := e.loop
  simp at state exp g
  have ptr : BitVec.ofNat 64 i * 184#64 + s.regs.rdx = peer s.regs.rdx i := by
    rw [peer_equation,BitVec.add_comm]
  have prev := h.held
  simp [Preserved,h.shape] at prev
  have cur : winner q i = winner q (i+1) := by rw [winner_step q lt]; simp [keep]
  have ca := keep
  unfold retained at ca
  have proof : Located b t path ∧ trace t path = visit b s q i ∧ Invariant b s (roll t path) q i := by
    refine ⟨?_,?_,?_⟩
    all_goals try apply Invariant.mk
    all_goals try apply Fixed.mk
    all_goals simp [path,visit,roll,trace,Located,offsets,effect,effectWith,store,load,observationAt,instructions,sites,
      Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,Value.writeView,Cpu.undefBit,
      ShellSize.X86_64.multiplied,widened,show Value.trunc .d 0#64 = 0#64 from by decide,
      BitVec.add_assoc,cmp,branch,Cpu.setRipChecked,
      Preserved,e.codeImage,lp,h.pc,h.live,h.memory,h.count,h.best,h.least,h.stack,h.peers,
      h.shape,h.rows,h.output,decrease,ptr,zeroCompare,show ∀ (x : Val) (f : Flags), Cc.eval .ne (Flags.sub .d x 2#64 f) = decide (x.setWidth 32 ≠ 2#32) from stateFlag,higher,cur,keep,ca,
      nz,state,exp,inc]
    all_goals try exact prev
    all_goals try rfl
  have run := proof.1.run e.code (by
    rw [proof.2.1]
    simp [visit,keep,permits,g.1,g.2])
  exact ⟨_,proof.2.1 ▸ run,proof.2.2⟩

theorem later (e : Boundary r b s q) (h : Invariant b s t q (i+1)) (lt : i < q.count)
    (keep : retained q i) (gt : ¬ (q.entry i).expires ≤ expiry q (winner q (i+1))) :
    ∃ u, Segment r b t (visit b s q i) u ∧ Invariant b s u q i := by
  let path : List (Fin 29) := [4, 5, 6, 7, 8, 9, 10, 11, 12, 13]
  have nz := nonzero e.valid lt
  have inc : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i+1) := (BitVec.ofNat_add ..).symm
  have g := e.reads i lt
  obtain ⟨state,exp⟩ := e.table i lt
  have lp : canonical (b+21#64) = true := e.loop
  simp at state exp g
  have ptr : BitVec.ofNat 64 i * 184#64 + s.regs.rdx = peer s.regs.rdx i := by
    rw [peer_equation,BitVec.add_comm]
  have prev := h.held
  simp [Preserved,h.shape] at prev
  have cur : winner q i = winner q (i+1) := by rw [winner_step q lt]; simp [keep,gt]
  have ca := keep
  unfold retained at ca
  have ord := Nat.lt_of_not_le (mt (BitVec.le_def.mpr) gt)
  have proof : Located b t path ∧ trace t path = visit b s q i ∧ Invariant b s (roll t path) q i := by
    refine ⟨?_,?_,?_⟩
    all_goals try apply Invariant.mk
    all_goals try apply Fixed.mk
    all_goals simp [path,visit,roll,trace,Located,offsets,effect,effectWith,store,load,observationAt,instructions,sites,
      Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,Value.writeView,Cpu.undefBit,
      ShellSize.X86_64.multiplied,widened,show Value.trunc .d 0#64 = 0#64 from by decide,
      BitVec.add_assoc,cmp,branch,Cpu.setRipChecked,
      Preserved,e.codeImage,lp,h.pc,h.live,h.memory,h.count,h.best,h.least,h.stack,h.peers,
      h.shape,h.rows,h.output,decrease,ptr,zeroCompare,show ∀ (x : Val) (f : Flags), Cc.eval .ne (Flags.sub .d x 2#64 f) = decide (x.setWidth 32 ≠ 2#32) from stateFlag,higher,cur,keep,ca,
      nz,state,exp,inc,ord,gt]
    all_goals try exact prev
    all_goals try rfl
  have run := proof.1.run e.code (by
    rw [proof.2.1]
    simp [visit,keep,permits,g.1,g.2,gt])
  exact ⟨_,proof.2.1 ▸ run,proof.2.2⟩


structure Candidate (b : Val) (s t : Cpu) (q : Request) (i : Nat) : Prop extends Fixed s t where
  pc : t.rip = b+60
  memory : t.mem = s.mem
  shape : t.regs.rdi = s.regs.rdi
  rows : t.regs.rsi = s.regs.rsi
  peers : t.regs.rdx = s.regs.rdx
  output : t.regs.rcx = s.regs.rcx
  count : t.regs.r8 = BitVec.ofNat 64 i
  expires : t.regs.rax = (q.entry i).expires

def update (b : Val) : List Observation :=
  [⟨b+60,3,none,none⟩,⟨b+63,4,none,none⟩,⟨b+67,2,none,none⟩]

def seq (d : Val) (t : Cpu) : List (Fin 29) → Cpu
  | [] => t
  | j::js => seq d (effectWith d j t) js

theorem seq_back (t : Cpu) (xs : List (Fin 29)) : seq back t xs = roll t xs := by
  induction xs generalizing t with
  | nil => rfl
  | cons j js ih => exact ih _

theorem move (e : Boundary r b s q) (h : Candidate b s t q i)
    (cur : winner q i = some i) :
    ∀ (d : BitVec 64), 69#64 + d = 21#64 →
          Invariant b s (seq d t [14,15,16]) q i := by
  intro d eq
  have lp : canonical (b+21#64) = true := e.loop
  have inc : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i+1) := (BitVec.ofNat_add ..).symm
  have prev := h.held
  simp [Preserved,h.shape] at prev
  apply Invariant.mk
  all_goals try apply Fixed.mk
  all_goals simp [seq,effect,effectWith,Cpu.setRip,Cpu.setReg,Regs.set,Value.writeView,
    Cpu.setRipChecked,Preserved,BitVec.add_assoc,eq,lp,h.pc,h.live,h.memory,h.count,
    h.expires,h.stack,h.peers,h.shape,h.rows,h.output,cur,inc,expiry,number]
  exact prev

theorem locatedUpdate (e : Boundary r b s q) (h : Candidate b s t q i) : Located b t [14,15,16] := by
  simp [update,roll,trace,Located,offsets,effect,effectWith,store,load,observationAt,instructions,sites,
      Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,Value.writeView,Cpu.undefBit,
      ShellSize.X86_64.multiplied,widened,show Value.trunc .d 0#64 = 0#64 from by decide,
      BitVec.add_assoc,Cpu.setRipChecked,Preserved,e.codeImage,
      h.pc,h.live,h.memory,h.count,h.expires,h.stack,h.peers,h.shape,h.rows,h.output,
      expiry,number]

theorem recordUpdate (h : Candidate b s t q i) : trace t [14,15,16] = update b := by
  simp [update,roll,trace,Located,offsets,effect,effectWith,store,load,observationAt,instructions,sites,
      Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,Value.writeView,Cpu.undefBit,
      ShellSize.X86_64.multiplied,widened,show Value.trunc .d 0#64 = 0#64 from by decide,
      BitVec.add_assoc,Cpu.setRipChecked,Preserved,
      h.pc,h.live,h.memory,h.count,h.expires,h.stack,h.peers,h.shape,h.rows,h.output,
      expiry,number]

theorem backEq : 69#64 + back = 21#64 := by decide +kernel

theorem commit (e : Boundary r b s q) (h : Candidate b s t q i)
    (cur : winner q i = some i) :
    ∃ u, Segment r b t (update b) u ∧ Invariant b s u q i := by
  have loc := locatedUpdate e h
  have recd := recordUpdate h
  have run := loc.run e.code (by rw [recd]; simp [update,permits])
  refine ⟨_,recd ▸ run,?_⟩
  rw [← seq_back]
  exact move e h cur back backEq

theorem choose (e : Boundary r b s q) (h : Invariant b s t q (i+1)) (lt : i < q.count)
    (keep : retained q i) (le : (q.entry i).expires ≤ expiry q (winner q (i+1))) :
    ∃ u, Segment r b t (visit b s q i) u ∧ Invariant b s u q i := by
  let path : List (Fin 29) := [4, 5, 6, 7, 8, 9, 10, 11, 12, 13]
  have nz := nonzero e.valid lt
  have inc : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i+1) := (BitVec.ofNat_add ..).symm
  have g := e.reads i lt
  obtain ⟨state,exp⟩ := e.table i lt
  have lp : canonical (b+21#64) = true := e.loop
  simp at state exp g
  have ptr : BitVec.ofNat 64 i * 184#64 + s.regs.rdx = peer s.regs.rdx i := by
    rw [peer_equation,BitVec.add_comm]
  have prev := h.held
  simp [Preserved,h.shape] at prev
  have cur : winner q i = some i := by rw [winner_step q lt]; simp [keep,le]
  have ca := keep
  unfold retained at ca
  have ord := Nat.not_lt_of_ge (BitVec.le_def.mp le)
  have proof : Located b t path ∧ trace t path ++ update b = visit b s q i ∧ Candidate b s (roll t path) q i := by
    refine ⟨?_,?_,?_⟩
    all_goals try apply Candidate.mk
    all_goals try apply Fixed.mk
    all_goals simp [path,visit,update,roll,trace,Located,offsets,effect,effectWith,store,load,observationAt,instructions,sites,
      Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,Value.writeView,Cpu.undefBit,
      ShellSize.X86_64.multiplied,widened,show Value.trunc .d 0#64 = 0#64 from by decide,
      BitVec.add_assoc,cmp,branch,Cpu.setRipChecked,
      Preserved,e.codeImage,lp,h.pc,h.live,h.memory,h.count,h.best,h.least,h.stack,h.peers,
      h.shape,h.rows,h.output,decrease,ptr,zeroCompare,show ∀ (x : Val) (f : Flags), Cc.eval .ne (Flags.sub .d x 2#64 f) = decide (x.setWidth 32 ≠ 2#32) from stateFlag,higher,cur,keep,ca,
      nz,state,exp,inc,ord,le]
    all_goals try exact prev
    all_goals try rfl
  have run := proof.1.run e.code (by
    intro o mem
    have ok : ∀ x ∈ visit b s q i, permits r x := by simp [visit,keep,le,permits,g.1,g.2]
    apply ok
    rw [← proof.2.1]
    exact List.mem_append_left _ mem)
  obtain ⟨u,last,done⟩ := commit e proof.2.2 cur
  exact ⟨u,proof.2.1 ▸ run.append last,done⟩

end Libp2p.PeerEvict.X86_64
