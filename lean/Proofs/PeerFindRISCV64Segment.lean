import Proofs.PeerFindRISCV64Schedule

noncomputable section
namespace Libp2p.PeerFind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open Copy.RISCV64 (Event DataAccess)

open Copy.RISCV64 (Peer applyPeers applyPeers_regs)
open ByteComparison.RISCV64 (Within)
set_option maxRecDepth 6000

structure Layout where
  p : Placement
  base : Address
  reads : List Region
  writes : List Region

def Layout.protectedData (l : Layout) := l.reads ++ l.writes

def Confined (l : Layout) (events : List Event) : Prop :=
  ∀ e ∈ events, (Span ⟨l.base, executableExtent⟩ e.1 4 ∨
    ByteComparison.RISCV64.CodeWithin (compareAt l.base) e.1) ∧
    ∀ a ∈ e.2, Within l.reads l.writes a

structure Code (l : Layout) (initial : Machine) : Prop where
  boundary : Boundary l.p initial l.base l.writes
  image : ImageMapped (l.p.view initial) l.base
  valid : (⟨l.base, executableExtent⟩ : Region).Valid
  even : l.base.toNat % 2 = 0

structure At (l : Layout) (initial : Machine) (i : Index) (s : Machine) : Prop where
  code : Code l initial
  frame : Frame l.p l.writes initial s
  pc : s.regs.get? .PC = some (sitePC l.base i)

def plain (base : Address) (i : Index) : Event := (sitePC base i, [])
def reading (base : Address) (i : Index) (a : Address) (n : Nat := 8) : Event :=
  (sitePC base i, [⟨a,n,false⟩])
def writing (base : Address) (i : Index) (a : Address) : Event :=
  (sitePC base i, [⟨a,8,true⟩])

def Segment (l : Layout) (s t : Machine) (bound : Nat) (events : List Event) : Prop :=
  Path l.p l.base l.protectedData events s t ∧ Confined l events ∧ events.length ≤ bound

variable {l : Layout} {initial s t u : Machine} {i j : Index} {n k : Nat}

theorem At.context (h : At l initial i s) : Context l.p l.base initial s :=
  h.frame.context h.code.boundary h.code.image h.code.valid h.code.even

theorem At.fetch (h : At l initial i s) : FetchContext (l.p.view s) s l.base i :=
  h.context.codeAt h.code.boundary h.pc

theorem Segment.refl (l : Layout) (s : Machine) : Segment l s s 0 [] :=
  ⟨.done _, by simp [Confined], Nat.le_refl _⟩

theorem Segment.append {a b : List Event} (first : Segment l s t n a) (second : Segment l t u k b) :
    Segment l s u (n+k) (a ++ b) := by
  obtain ⟨pa,ca,na⟩ := first
  obtain ⟨pb,cb,nb⟩ := second
  refine ⟨pa.append pb, ?_, by rw [List.length_append]; exact Nat.add_le_add na nb⟩
  intro e h
  rcases List.mem_append.mp h with ha | hb
  · exact ca e ha
  · exact cb e hb

theorem Segment.weaken {es : List Event} (seg : Segment l s t n es) (bound : n ≤ k) : Segment l s t k es := by
  obtain ⟨run,confined,len⟩ := seg
  exact ⟨run,confined,Nat.le_trans len bound⟩

theorem At.single {data : List DataAccess} (h : At l initial i s) (one : LocalAt l.p l.base l.protectedData i s t)
    (actual : dataAt s i = data) (access : ∀ a ∈ data, Within l.reads l.writes a) :
    Segment l s t 1 [(sitePC l.base i,data)] := by
  subst data
  refine ⟨.step one (.done _),?_,Nat.le_refl 1⟩
  intro e mem
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨.inl (code_span _ h.code.valid _ 4 (site_bounds (siteMember i)).1), access⟩

def noMemory (i : Index) : Bool :=
  match (siteAt i).scalar with
  | .LOAD _ | .STORE _ => false
  | _ => true

theorem noMemory_empty (s : Machine) (h : noMemory i = true) : dataAt s i = [] := by
  unfold dataAt
  unfold noMemory at h
  split <;> simp_all only [Bool.false_eq_true]

theorem At.scalar (h : At l initial i s) (none : noMemory i = true)
    (transition : Machine → Machine)
    (commute : ∀ state peers, transition (applyPeers state peers) = applyPeers (transition state) peers)
    (step : ∀ u, u.regs = s.regs → Stable l.p initial u → FetchContext (l.p.view u) u l.base i →
      fetchedStep l.base i u (transition u)) : Segment l s (transition s) 1 [plain l.base i] :=
  h.single (h.context.localRegisters h.code.boundary h.pc transition commute step)
    (noMemory_empty s none) (by simp)

theorem At.reg (h : At l initial i s) (none : noMemory i = true)
    (d : G) (v : Address) (next : sequential l.base i = sitePC l.base j)
    (step : ∀ u, u.regs = s.regs → FetchContext (l.p.view u) u l.base i →
      fetchedStep l.base i u (regStep l.base i d v u)) :
    Segment l s (regStep l.base i d v s) 1 [plain l.base i] ∧ At l initial j (regStep l.base i d v s) :=
  ⟨h.scalar none (regStep l.base i d v) (regStep_peers _ _ _ _) (fun u same _ => step u same),
    h.code,h.frame.reg _ _ _ _,(regStep_pc _ _ _ _ _).trans (congrArg some next)⟩

#print axioms At.reg

end Libp2p.PeerFind.RISCV64
