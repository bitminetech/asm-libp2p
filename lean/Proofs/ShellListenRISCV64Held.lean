import Models.ShellListenRISCV64Native
import Proofs.ShellListenRISCV64Start
namespace Libp2p.ShellListen.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}

structure Held (p : Placement) (s : Machine) (state : Args) (stop : Address)
    (t : Machine) : Prop where
  saved : Saved p state stop t
  count : readAt p t (state.ctx+32) = word state.request.count
  memory : Same (changes p state) s t

def Scratch (p : Placement) (state : Args) (x : Word) :=
  ∃ i, 56 ≤ i ∧ i < 208 ∧ x = p.physical (state.frame+word i)

def Private (p : Placement) (state : Args) (x : Word) :=
  Scratch p state x ∨ InRange p state.result 40 x

theorem Private.inside {x : Word} (h : Private p state x) : changes p state x := by
  rcases h with ⟨i,_,fit,eq⟩|out
  · exact .inl ⟨i,fit,eq⟩
  · exact .inr (.inl out)

theorem Held.congr (h : Held p s state stop t) (eq : u.mem = t.mem) : Held p s state stop u :=
  ⟨h.saved.congr eq,by simpa only [readAt,Placement.view,eq] using h.count,h.memory.congr eq⟩

theorem savedAfter (_b : Boundary p s base state stop) (saved : Saved p state stop t)
    {P : Address → Prop} (same : Same P t u)
    (away : ∀ x, P x → ∀ j < 56, x ≠ p.physical (state.frame+word j)) :
    Saved p state stop u := by
  have keep (i : Nat) (fit : i+8 ≤ 56) :
      readAt p u (state.frame+word i) = readAt p t (state.frame+word i) := by
    apply Same.read same
    rintro x ⟨j,hj,eq⟩ h
    apply away x h (i+j) (by omega)
    simpa only [word,BitVec.ofNat_add,BitVec.add_assoc] using eq
  exact ⟨(keep 0 (by decide)).trans saved.s0,
    (keep 8 (by decide)).trans saved.s1,
    (keep 16 (by decide)).trans saved.s2,
    (keep 24 (by decide)).trans saved.s3,
    (keep 32 (by decide)).trans saved.s4,
    (keep 40 (by decide)).trans saved.s5,
    (keep 48 (by decide)).trans saved.s6⟩

theorem Held.after (b : Boundary p s base state stop) (h : Held p s state stop t)
    (same : Same (Private p state) t u) : Held p s state stop u := by
  refine ⟨savedAfter b h.saved same ?_,Eq.trans (Same.read same ?_) h.count,
    h.memory.trans (fun x free => same x (fun hit => free hit.inside))⟩
  · rintro x (⟨k,_,hk,hs⟩|out) j hj eq
    · have := b.stackDistinct k hk j (by omega) (hs.symm.trans eq)
      omega
    · exact (b.resultSeparate x out).2 ⟨j,by omega,eq⟩
  · rintro x ⟨i,hi,eq⟩ hit
    have inside : InRange p state.ctx state.extent x := by
      refine ⟨32 + i,by unfold Args.extent;omega,?_⟩
      simpa [word,BitVec.ofNat_add,BitVec.add_assoc] using eq
    rcases hit with ⟨k,_,hk,hs⟩|out
    · exact b.stackSeparate x ⟨k,hk,hs⟩ inside
    · exact (b.resultSeparate x out).1 inside

theorem Held.code (links : Linked p s base state) (b : Boundary p s base state stop)
    (h : Held p s state stop t) : ImageMapped (p.view t) base := by
  intro i hi
  refine Eq.trans ?_ (b.image i hi)
  exact congrArg (fun v : Option (BitVec 8) => v.getD 0) (h.memory _ (links.localCode i hi))

theorem stackAligned (b : Boundary p s base state stop) : state.frame.toNat%16 = 0 := by
  have lo := b.reserve
  have ok := b.stackAligned
  rw [Args.frame,BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact lo)]
  change (state.sp.toNat - 208) % 16 = 0
  omega

theorem Held.input (b : Boundary p s base state stop) (h : Held p s state stop t)
    (i : Nat) (hi : i+8 ≤ 32) : readAt p t (state.input+word i) = readAt p s (state.input+word i) := by
  apply h.memory.read
  rintro x ⟨j,hj,eq⟩ (stk|out|ctx)
  all_goals
    have free := b.inputSeparate x ⟨i+j,by omega,by simpa [word,BitVec.ofNat_add,BitVec.add_assoc] using eq⟩
  · exact free.2.1 stk
  · exact free.2.2 out
  · exact free.1 ctx

structure Prepared (p : Placement) (s : Machine) (state : Args) (stop : Word) (u : Machine) : Prop where
  held : Held p s state stop u
  clean : Cleared p s state u

theorem Prepared.congr (h : Prepared p s state stop t) (eq : u.mem = t.mem) :
    Prepared p s state stop u := by
  refine ⟨h.held.congr eq,?_⟩
  obtain ⟨x,same,blanked⟩ := h.clean
  exact ⟨x,same,fun a free => by rw [eq]; exact blanked a free⟩

theorem Prepared.after (b : Boundary p s base state stop) (h : Prepared p s state stop t)
    (same : Same (Scratch p state) t u) : Prepared p s state stop u := by
  refine ⟨h.held.after b (fun x free => same x (fun hit => free (.inl hit))),?_⟩
  obtain ⟨x,old,blanked⟩ := h.clean
  refine ⟨x,old,fun a free => Eq.trans (same a ?_) (blanked a free)⟩
  rintro ⟨i,_,hi,eq⟩
  exact free ⟨i,hi,eq⟩

theorem Prepared.scratchWrite (b : Boundary p s base state stop) (h : Prepared p s state stop t)
    (i : Nat) (hi : i+8 ≤ 208) (lo : 56 ≤ i) (align : i%8 = 0) (v : Word) :
    Prepared p s state stop (store p t (state.frame+word i) v) := by
  apply h.after b
  intro x free
  apply ShellLayout.RISCV64.patchWord_outside
  intro j hj eq
  apply free
  refine ⟨i+j,by omega,by omega,?_⟩
  rw [eq,← b.contiguous _ (scratch b i hi align) j hj]
  simp [word,BitVec.ofNat_add,BitVec.add_assoc]

theorem Prepared.resume (b : Boundary p s base state stop) (h : Prepared p s state stop t)
    {j : Fin 105} {res : Word} (r : Reply p base state j res t u) :
    Prepared p s state stop u := by
  apply h.after b
  intro x free
  apply r.memory x
  rintro _ ⟨i,hi,eq⟩
  apply free
  refine ⟨64 + i,by omega,by omega,?_⟩
  simpa [source,word,BitVec.ofNat_add,BitVec.add_assoc] using eq

structure Cursor (state : Args) (u : Machine) : Prop where
  sp : u.regs.get? .x2 = some state.frame
  ctx : u.regs.get? .x9 = some state.ctx
  input : u.regs.get? .x18 = some state.input
  result : u.regs.get? .x19 = some state.result

structure At (p : Placement) (s : Machine) (base : Word) (state : Args) (stop : Word)
    (j : Fin 105) (t : Machine) : Prop where
  live : Live p s base t j
  cursor : Cursor state t
  prep : Prepared p s state stop t

structure Active (p : Placement) (s : Machine) (base : Word) (state : Args) (stop fd : Word)
    (j : Fin 105) (t : Machine) : Prop extends At p s base state stop j t where
  token : t.regs.get? .x22 = some fd

end Libp2p.ShellListen.RISCV64
