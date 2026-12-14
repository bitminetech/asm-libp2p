import Proofs.ShellEventRISCV64Return

namespace Libp2p.ShellEvent.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
set_option maxRecDepth 4500
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

structure Invariant (t : Machine) (state : Address) (q : Request) (i : Nat) : Prop where
  cursor : t.regs.get? .x12 = some (displacement i)
  pointer : t.regs.get? .x13 = some (dest state q)
  size : t.regs.get? .x15 = some (BitVec.ofNat 64 q.length)

def roundTrace (base ptr : Address) (i : Nat) : List Observation :=
  [event base 14, event base 15, event base 16 (some (ptr + displacement i,8)),
   event base 17, event base 18]

theorem one {p : Placement} {s t : Machine} {base state query stop : Address}
    {q : Request} {i : Nat} (b : Boundary p s base state query stop q) (ok : Fits q)
    (live : Live p s base t 14) (inv : Invariant t state q i) (inside : i < q.words) :
    ∃ u, Prefix p base stop state query q t (roundTrace base (dest state q) i) u ∧
      Live p s base u 14 ∧ Invariant u state q (i+1) ∧
      u.mem = (store p t (dest state q + displacement i) 0).mem := by
  have h14 := test b live inv.cursor inv.size
  rw [if_neg (displacement_ne b.valid inside)] at h14
  let m15 := fallthrough base 14 t
  have l15 : Live p s base m15 15 := live.fallen rfl
  have ptr : m15.regs.get? .x13 = some (dest state q) :=
    (reg_fallen base 14 t _ (by decide) (by decide)).trans inv.pointer
  have cur : m15.regs.get? .x12 = some (displacement i) :=
    (reg_fallen base 14 t _ (by decide) (by decide)).trans inv.cursor
  have h15 := op15 b l15 ptr cur
  let addr := dest state q + displacement i
  let m16 := writeAdvanced base 15 m15 .x16 addr
  have l16 : Live p s base m16 16 := l15.written .x16 _ rfl rfl
  have dest16 : m16.regs.get? .x16 = some addr := read_written_same _ _ _ _ _ (by decide)
  have h16 := store_prefix b ok (.body i inside) 16 l16 (word := 0) (ptr := addr)
    (.Regidx 0) (.Regidx 16) 0 rfl (BitVec.add_zero _)
    (fun u regs => reg16 u _ (prep_read dest16 regs (by decide))) (fun u _ => read_x0 u)
  rw [observe16 _ _ _ dest16] at h16
  let m17 := stored 16 base (p.physical addr) 0 m16
  have l17 : Live p s base m17 17 := l16.stored_next b ok (.body i inside) 0 rfl
  have cur17 : m17.regs.get? .x12 = some (displacement i) := by
    simp (disch := decide) only [m17,m16,stored,patch_regs,writeAdvanced,finishAt,prepared,
      read_put_other,cur]
  have h17 := op17 b l17 cur17
  rw [show displacement i + 8#64 = displacement (i+1) from displacement_next i] at h17
  let m18 := writeAdvanced base 17 m17 .x12 (displacement (i+1))
  have l18 : Live p s base m18 18 := l17.written .x12 _ rfl rfl
  have h18 := back b l18
  refine ⟨_, h14.append (h15.append (h16.append (h17.append h18))), l18.jumped, ?_, ?_⟩
  · constructor <;> simp (disch := decide) only [m18,m17,m16,m15,stored,patch_regs,writeAdvanced,
      jumpAdvanced,fallthrough,finishAt,prepared,read_put,read_put_other,inv.pointer,inv.size]
  · exact stored_memory (p := p) 16 base addr 0 (t := m16) (u := t) rfl

theorem clear {p : Placement} {s t a : Machine} {base state query stop : Address}
    {q : Request} {i n : Nat} (b : Boundary p s base state query stop q) (ok : Fits q)
    (live : Live p s base t 14) (inv : Invariant t state q i)
    (left : i+n=q.words) (same : t.mem = a.mem) :
    ∃ final, ClosedExecution base stop (PeerSafe p base state query stop q) t
        (loopTrace base (dest state q) i n) final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧
      final.mem = (fill (store p) (dest state q) i a n).mem := by
  induction n generalizing i t a with
  | zero =>
    have eq : displacement i = BitVec.ofNat 64 q.length := by rw [Nat.add_zero] at left; rw [left]; rfl
    have pre := test b live inv.cursor inv.size
    rw [if_pos eq] at pre
    obtain ⟨f, run, stable, status, mem⟩ := finish b 19 20 live.jumped 0 rfl rfl rfl (by decide) (by decide)
    exact ⟨f, pre _ _ run, stable, status, mem.trans same⟩
  | succ n ih =>
    obtain ⟨u, path, next, after, mem⟩ := one b ok live inv (by omega)
    have update : u.mem = (store p a (dest state q + displacement i) 0).mem :=
      mem.trans (VarintLength.RISCV64.patchWord_mem_congr _ _ _ _ same)
    obtain ⟨f, run, stable, status, memory⟩ := ih next after (by omega) update
    exact ⟨f, path _ _ run, stable, status, memory⟩


end Libp2p.ShellEvent.RISCV64
