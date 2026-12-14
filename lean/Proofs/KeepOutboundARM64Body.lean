import Requirements.KeepOutboundARM64Access
import Proofs.KeepOutboundARM64Spill
import Proofs.KeepOutboundARM64Setup
import Proofs.KeepOutboundSimulation

namespace Libp2p.KeepOutbound.ARM64
open Arm64
open Reference.KeepOutbound
open ListOutbound.ARM64 (Span)
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

variable {c : Context} {s t u : State} {m n : Memory} {a b : Address}
open VarintLength.ARM64 (write64_outside write8_perm write8_allPerm read64_after_write64 read64_write64_disjoint)
open MplexHeader.ARM64.Memory (Agree)
variable {ps : List Peer} {q : Cursor} {i j k : Nat}

structure Data (c : Context) (s : State) (ps : List Peer) (m : Memory) : Prop where
  frame : Frame c s m
  saved : Saved c s m
  contents : Contents c m ps
  perm : ps.Perm c.input.peers

theorem Data.temp (h : Data c s ps m) (e : Entry c s) (lo : 12 ≤ k) (hi : k < 14) (v : Address) :
    Data c s ps (m.write64 (c.stackAt k) v) :=
  ⟨h.frame.stackWrite e hi _,h.saved.temp lo hi _,h.contents.stackWrite e hi _ h.perm.length_eq,h.perm⟩

structure Live (c : Context) (s : State) (ps : List Peer) (t : State) : Prop where
  data : Data c s ps t.mem
  running : t.status = .Running
  sp : t.sp = c.stack
  platform : t.readReg64 (.gpr 18) = s.readReg64 (.gpr 18)

structure Body (c : Context) (s : State) (q : Cursor) (t : State) : Prop extends Live c s q.peers t where
  array : t.readReg64 (.gpr 19) = c.array
  kept : (t.readReg64 (.gpr 20)).toNat = prefixSize c.input
  size : (t.readReg64 (.gpr 21)).toNat = c.input.peers.length
  total : (t.readReg64 (.gpr 22)).toNat = q.total
  forward : (t.readReg64 (.gpr 23)).toNat = q.i
  reverse : q.phase ≠ .count → (t.readReg64 (.gpr 24)).toNat = q.j
  quota : (t.readReg64 (.gpr 25)).toNat = c.input.quota
  node : t.readReg64 (.gpr 26) = c.node

def headSite : Phase → Nat
  | .count => 15
  | .forward => 29
  | .reverse => 41

def Inv (c : Context) (s : State) (q : Cursor) (t : State) :=
  Body c s q t ∧ t.pc = atSite c.base (headSite q.phase)

def Done (c : Context) (s : State) (ps : List Peer) (t : State) :=
  Live c s ps t ∧ t.pc = atSite c.base 58

theorem Body.aligned (h : Body c s q t) (e : Entry c s) : t.spAligned = true :=
  (MplexHeader.ARM64.sp_alignment _).mpr (h.sp.symm ▸ e.frameAligned)

theorem Body.update (h : Body c s q t) (d : Data c s q.peers u.mem) (run : u.status = .Running)
    (sp : u.sp = t.sp) (high : High t u) : Body c s q u :=
  ⟨⟨d,run,sp.trans h.sp,high.x18.trans h.platform⟩,high.x19.trans h.array,
    (congrArg BitVec.toNat high.x20).trans h.kept,(congrArg BitVec.toNat high.x21).trans h.size,
    (congrArg BitVec.toNat high.x22).trans h.total,(congrArg BitVec.toNat high.x23).trans h.forward,
    fun ne => (congrArg BitVec.toNat high.x24).trans (h.reverse ne),
    (congrArg BitVec.toNat high.x25).trans h.quota,high.x26.trans h.node⟩

theorem Body.same (h : Body c s q t) (run : u.status = .Running) (mem : u.mem = t.mem)
    (sp : u.sp = t.sp) (regs : u.regs = t.regs) : Body c s q u := by
  apply h.update (mem.symm ▸ h.data) run sp
  constructor <;> simp only [State.readReg64,regs]

def plain (c : Context) (n : Nat) : Access := (atSite c.base n,none)
def element (c : Context) (n i : Nat) (w : Bool) : Access :=
  (atSite c.base n,some ⟨c.cell i,4,w⟩)

structure Steps (c : Context) (tr : List Access) (s t : State) : Prop where
  run : Retires c.base tr s t
  safe : Safe c tr

theorem Steps.join {a b : List Access} (h : Steps c a s t) (r : Steps c b t u) : Steps c (a++b) s u := by
  refine ⟨h.run.append r.run,?_⟩
  intro ev mem
  exact (List.mem_append.mp mem).elim (h.safe ev) (r.safe ev)

theorem Run.steps {i j : Nat} (r : Run c.base [(atSite c.base i,none),(atSite c.base j,none)] s t) :
    Steps c [plain c i,plain c j] s t := by
  refine ⟨r.retire,?_⟩
  intro e he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl <;> exact .none

theorem Step.steps {n : Nat} (r : Step c.base n s t none) : Steps c [plain c n] s t := by
  refine ⟨r,?_⟩
  intro e he
  obtain rfl := List.mem_singleton.mp he
  exact .none

theorem Step.element {n : Nat} {w : Bool} (h : i < c.input.peers.length)
    (r : Step c.base n s t (some ⟨c.cell i,4,w⟩)) : Steps c [element c n i w] s t := by
  refine ⟨r,?_⟩
  intro e he
  obtain rfl := List.mem_singleton.mp he
  exact .list h

end Libp2p.KeepOutbound.ARM64
