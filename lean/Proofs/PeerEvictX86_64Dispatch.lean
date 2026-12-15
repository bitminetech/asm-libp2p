import Proofs.PeerEvictX86_64Visit

namespace Libp2p.PeerEvict.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights Preserved)
open VarintPut.X86_64 (Observation Region Within)
open ShellAddress.X86_64 (widened)
set_option maxRecDepth 18000
set_option maxHeartbeats 11000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t : Cpu} {q : Request} {i : Nat}

theorem loop (e : Boundary r b s q) (n : Nat) (bound : n ≤ q.count) (h : Invariant b s t q n) :
    ∃ u, Segment r b t (scan b s q n) u ∧ Invariant b s u q 0 := by
  induction n generalizing t with
  | zero => exact ⟨t,.stop _,h⟩
  | succ n ih =>
    have step : ∃ u, Segment r b t (visit b s q n) u ∧ Invariant b s u q n := by
      by_cases r : retained q n
      · by_cases le : (q.entry n).expires ≤ expiry q (winner q (n+1))
        · exact choose e h bound r le
        exact later e h bound r le
      exact skip e h bound r
    obtain ⟨u,visitRun,inv⟩ := step
    obtain ⟨v,body,done⟩ := ih (by omega) inv
    exact ⟨v,visitRun.append body,done⟩

theorem search (e : Boundary r b s q) :
    ∃ t, Segment r b s (initial b s ++ scan b s q q.count) t ∧ Invariant b s t q 0 := by
  obtain ⟨u,pre,inv⟩ := init e
  obtain ⟨t,body,done⟩ := loop e q.count (Nat.le_refl _) inv
  exact ⟨t,pre.append body,done⟩

structure Args (b : Val) (s u : Cpu) (q : Request) (i : Nat) : Prop where
  pc : u.rip = b+192
  live : u.ms = none
  stack : u.regs.rsp = frame s
  held : Preserved s u
  memory : u.mem = spills b s q
  shape : u.regs.rdi = s.regs.rdi
  row : u.regs.rsi = topicRow s.regs.rsi q i
  slot : u.regs.rdx = peer s.regs.rdx i

theorem down (p : BitVec 64) : p - 8#64 - 8#64 = p - 16#64 := by bv_omega
theorem scaled (p : Word) (q : Request) (i : Nat) :
    topicRow p q i = p + BitVec.ofNat 64 i * BitVec.ofNat 64 q.row.count * 8#64 := by
  rw [topicRow,Nat.mul_comm q.row.count,BitVec.ofNat_mul,BitVec.ofNat_mul]

theorem absent (e : Boundary r b s q) (h : Invariant b s t q 0) (hit : selected q = none) :
    ∃ u, Segment r b t (dispatch b s q) u ∧ Fixed s u ∧ u.rip = b+105 ∧ u.mem = marked s q := by
  let path : List (Fin 29) := [4,5,17,18,19]
  have im := loaded e (markStable s q)
  have word : (marked s q).readSize .q s.regs.rdi = BitVec.ofNat 64 q.row.count :=
    ((markStable s q).read fun a ha hz => (e.separate a hz).2.2.1
      (by obtain ⟨j,hj,eq⟩ := ha; exact ⟨j,by omega,eq⟩)).trans e.fields.1
  have best : t.regs.r9 = result q := h.best
  have cnt : t.regs.r8 = 0#64 := h.count
  have flag := number_bound e.valid 0
  change result q = 0#64 ↔ selected q = none at flag
  have prev := h.held
  have a := e.dispatch
  have c := e.target
  have ret := e.resumePC
  have g0 := e.header 0 (by decide)
  have g1 := e.stack.2
  simp [Preserved,h.shape] at prev
  simp [marked] at word im
  simp [frame] at g0 g1 a c ret
  have z := flag.mpr hit
  rw [z] at im
  have proof : Located b t path ∧ trace t path = dispatch b s q ∧ Fixed s (roll t path) ∧ (roll t path).rip = b+105 ∧ (roll t path).mem = marked s q := by
    refine ⟨?_,?_,?_,?_,?_⟩
    all_goals try apply Fixed.mk
    all_goals simp [path,dispatch,roll,trace,Located,offsets,effect,effectWith,store,load,observationAt,instructions,sites,
      Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,Value.writeView,Cpu.undefBit,
      ShellSize.X86_64.multiplied,widened,show Value.trunc .d 0#64 = 0#64 from by decide,
      BitVec.add_assoc,cmp,branch,Cpu.setRipChecked,callEffect,callDelta,
      Preserved,e.codeImage,h.pc,h.live,h.memory,cnt,best,h.stack,h.peers,h.shape,h.rows,h.output,
      zeroCompare,im,word,spills,marked,frame,scaled,peer_equation,down,hit,a,c,ret,z]
    all_goals try exact prev
  have run := proof.1.run e.code (by
    rw [proof.2.1]
    simp [dispatch,hit,permits,g0,g1,e.write,frame])
  exact ⟨_,proof.2.1 ▸ run,proof.2.2⟩

theorem found (e : Boundary r b s q) (h : Invariant b s t q 0) (hit : selected q = some i) :
    ∃ u, Segment r b t (dispatch b s q) u ∧ Args b s u q i := by
  let path : List (Fin 29) := [4,5,17,18,19,20,21,22,23,24,25]
  have im := loaded e (markStable s q)
  have word : (marked s q).readSize .q s.regs.rdi = BitVec.ofNat 64 q.row.count :=
    ((markStable s q).read fun a ha hz => (e.separate a hz).2.2.1
      (by obtain ⟨j,hj,eq⟩ := ha; exact ⟨j,by omega,eq⟩)).trans e.fields.1
  have best : t.regs.r9 = result q := h.best
  have cnt : t.regs.r8 = 0#64 := h.count
  have flag := number_bound e.valid 0
  change result q = 0#64 ↔ selected q = none at flag
  have prev := h.held
  have a := e.dispatch
  have c := e.target
  have ret := e.resumePC
  have g0 := e.header 0 (by decide)
  have g1 := e.stack.2
  simp [Preserved,h.shape] at prev
  simp [marked] at word im
  simp [frame] at g0 g1 a c ret
  have nz : result q ≠ 0#64 := fun bad => by have ne := flag.mp bad; simp [hit] at ne
  have tag : result q - 1#64 = BitVec.ofNat 64 i := by simp [result,hit,number,decrease]
  have proof : Located b t path ∧ trace t path = dispatch b s q ∧ Args b s (roll t path) q i := by
    refine ⟨?_,?_,?_⟩
    all_goals try apply Args.mk
    all_goals simp [path,dispatch,roll,trace,Located,offsets,effect,effectWith,store,load,observationAt,instructions,sites,
      Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,Value.writeView,Cpu.undefBit,
      ShellSize.X86_64.multiplied,widened,show Value.trunc .d 0#64 = 0#64 from by decide,
      BitVec.add_assoc,cmp,branch,Cpu.setRipChecked,callEffect,callDelta,
      Preserved,e.codeImage,h.pc,h.live,h.memory,cnt,best,h.stack,h.peers,h.shape,h.rows,h.output,
      zeroCompare,im,word,spills,marked,frame,scaled,peer_equation,down,hit,a,c,ret,nz,tag]
    all_goals try exact prev
  have run := proof.1.run e.code (by
    rw [proof.2.1]
    simp [dispatch,hit,permits,g0,g1,e.write,frame])
  exact ⟨_,proof.2.1 ▸ run,proof.2.2⟩


end Libp2p.PeerEvict.X86_64
