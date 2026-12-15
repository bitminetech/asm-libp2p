import Proofs.PeerReleaseRISCV64Return

namespace Libp2p.PeerRelease.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
set_option maxRecDepth 4500
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

structure Invariant (t : Machine) (query : Address) (q : Request) (i : Nat) : Prop where
  row : t.regs.get? .x11 = some (cell query i)
  cursor : t.regs.get? .x12 = some (displacement i)
  size : t.regs.get? .x13 = some (BitVec.ofNat 64 q.count)

def roundTrace (base query : Address) (i : Nat) : List Observation :=
  [event base 3, event base 4 (some (cell query i,8)), event base 5, event base 6, event base 7]

theorem one {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} {i : Nat} (b : Boundary p s base state query out stop q)
    (live : Live p s base t 3) (inv : Invariant t query q i) (inside : i < q.count) :
    ∃ u, Prefix p base stop state query out q t (roundTrace base query i) u ∧
      Live p s base u 3 ∧ Invariant u query q (i+1) ∧
      u.mem = (store p t (cell query i) 0).mem := by
  have h3 := test b live inv.cursor inv.size
  rw [if_neg (displacement_ne b.valid inside)] at h3
  let m4 := fallthrough base 3 t
  have l4 : Live p s base m4 4 := live.fallen rfl
  have ptr : m4.regs.get? .x11 = some (cell query i) :=
    (reg_fallen base 3 t _ (by decide) (by decide)).trans inv.row
  have h4 := store_prefix b inside 4 l4 (word := 0) (ptr := cell query i)
    (.Regidx 0) (.Regidx 11) 0 rfl (BitVec.add_zero _)
    (fun u regs => reg11 u _ (prep_read ptr regs (by decide))) (fun _ _ => rfl)
  rw [observe4 _ _ _ ptr] at h4
  let m5 := stored 4 base (p.physical (cell query i)) 0 m4
  have l5 : Live p s base m5 5 := l4.stored_next b inside _ rfl
  have ptr5 : m5.regs.get? .x11 = some (cell query i) := by
    simp (disch := decide) only [m5,stored,patch_regs,prepared,read_put_other,ptr]
  have h5 := op5 b l5 ptr5
  rw [show cell query i + 8#64 = cell query (i+1) from cell_next _ _] at h5
  let m6 := writeAdvanced base 5 m5 .x11 (cell query (i+1))
  have l6 : Live p s base m6 6 := l5.written .x11 _ rfl rfl
  have cur : m6.regs.get? .x12 = some (displacement i) := by
    simp (disch := decide) only [m6,m5,m4,stored,patch_regs,writeAdvanced,finishAt,
      fallthrough,prepared,read_put_other,inv.cursor]
  have h6 := op6 b l6 cur
  rw [show displacement i + 1#64 = displacement (i+1) from displacement_next i] at h6
  let m7 := writeAdvanced base 6 m6 .x12 (displacement (i+1))
  have l7 : Live p s base m7 7 := l6.written .x12 _ rfl rfl
  have h7 := back b l7
  refine ⟨_, h3.append (h4.append (h5.append (h6.append h7))), l7.jumped, ?_, rfl⟩
  constructor <;> simp (disch := decide) only [m7,m6,m5,m4,stored,patch_regs,writeAdvanced,
    jumpAdvanced,fallthrough,finishAt,prepared,read_put,read_put_other,inv.size]

theorem clearBody {p : Placement} {s t a : Machine} {base state query out stop : Address}
    {q : Request} {i n : Nat} (b : Boundary p s base state query out stop q)
    (live : Live p s base t 3) (inv : Invariant t query q i)
    (left : i+n=q.count) (same : t.mem = a.mem) :
    ∃ final, ClosedExecution base stop (PeerSafe p base state query out stop q) t
        (loopTrace base query i n) final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧
      final.mem = (clear (store p) query i a n).mem := by
  induction n generalizing i t a with
  | zero =>
    have eq : displacement i = BitVec.ofNat 64 q.count := by rw [Nat.add_zero] at left; rw [left]; rfl
    have pre := test b live inv.cursor inv.size
    rw [if_pos eq] at pre
    obtain ⟨f, run, stable, status, mem⟩ := finish b 8 9 live.jumped 0 rfl rfl rfl (by decide) (by decide)
    exact ⟨f, pre _ _ run, stable, status, mem.trans same⟩
  | succ n ih =>
    obtain ⟨u, path, next, after, mem⟩ := one b live inv (by omega)
    have update : u.mem = (store p a (cell query i) 0).mem :=
      mem.trans (VarintLength.RISCV64.patchWord_mem_congr t a _ _ same)
    obtain ⟨f, run, stable, status, memory⟩ := ih next after (by omega) update
    exact ⟨f, path _ _ run, stable, status, memory⟩


end Libp2p.PeerRelease.RISCV64
