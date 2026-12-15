import Proofs.KeyProtoRISCV64Return

namespace Libp2p.KeyProto.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
set_option maxRecDepth 4500
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

def Payload (p : Placement) (t : Machine) (query : Address) (q : Request) : Prop :=
  ∀ i, i < q.count → mappedBytes (p.view t) (source query q + displacement i) 1 = q.payload i

theorem Payload.transfer {p : Placement} {t u : Machine} {query : Address} {q : Request}
    (h : Payload p t query q) (same : u.mem = t.mem) : Payload p u query q := by
  have view : p.view u = p.view t := by simp only [Placement.view, same]
  intro i hi
  rw [view, h i hi]

theorem Payload.storeByte {p : Placement} {s t : Machine} {base state query out stop output : Address}
    {q : Request} (h : Payload p t query q) (b : Boundary p s base state query out stop q)
    (field : OutByte out output) (v : BitVec 8) :
    Payload p (writeByte p t output v) query q := by
  intro i hi
  unfold writeByte
  rw [VarintLength.RISCV64.mappedBytes_patch_peer]
  · exact h i hi
  · intro k hk
    simpa only [source,displacement,BitVec.ofNat_add,BitVec.add_assoc] using
      b.outputQueryApart output field (q.offset + i + k) (by unfold Request.span; omega)

theorem Payload.storeWord {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (h : Payload p t query q) (b : Boundary p s base state query out stop q)
    (word : Address) : Payload p (store p t out word) query q := by
  unfold store VarintLength.RISCV64.patchWord
  generalize e : List.range 8 = indices
  have valid : ∀ j ∈ indices, j < 8 := by rw [← e]; simp
  clear e
  induction indices generalizing t with
  | nil => exact h
  | cons j rest ih =>
    apply ih
    · have hj := valid j (by simp)
      dsimp only
      rw [← b.contiguous j hj]
      exact h.storeByte b (output := out + BitVec.ofNat 64 j) ⟨j,by omega,rfl⟩ _
    · intro k hk
      exact valid k (by simp [hk])

theorem output_inside {q : Request} {i : Nat} (out : Address) (v : Valid q) (hi : i < q.count) :
    OutByte out (dest out q + displacement i) := by
  have cap := (bounds v).2
  unfold Request.total Request.length at cap
  exact ⟨8 + q.width + i, by omega, by
    simp only [dest, displacement, BitVec.ofNat_add, BitVec.add_assoc]⟩

theorem byte_congr {p : Placement} {t u : Machine} {a : Address} {v : BitVec 8} (same : t.mem = u.mem) :
    (writeByte p t a v).mem = (writeByte p u a v).mem := by
  simp only [writeByte, VarintLength.RISCV64.patchByte, same]

theorem byte_regs (s : Machine) (a : Address) (v : BitVec 8) :
    (VarintLength.RISCV64.patchByte s a v).regs = s.regs := rfl

structure Invariant (p : Placement) (t : Machine) (query out : Address) (q : Request) (i : Nat) : Prop where
  body : Payload p t query q
  source : t.regs.get? .x11 = some (source query q)
  cursor : t.regs.get? .x12 = some (displacement i)
  pointer : t.regs.get? .x15 = some (dest out q)
  size : t.regs.get? .x13 = some (BitVec.ofNat 64 q.count)

def roundTrace (base query ptr : Address) (i : Nat) : List Observation :=
  [event base 14, event base 15, event base 16 (some (query + displacement i,1)),
   event base 17, event base 18 (some (ptr + displacement i,1)),
   event base 19, event base 20]

theorem one {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} {i : Nat} (b : Boundary p s base state query out stop q)
    (live : Live p s base t 14) (inv : Invariant p t query out q i) (inside : i < q.count) :
    ∃ u, Prefix p base stop state query out q t (roundTrace base (source query q) (dest out q) i) u ∧
      Live p s base u 14 ∧ Invariant p u query out q (i+1) ∧
      u.mem = (writeByte p t (dest out q + displacement i) (q.payload i)).mem := by
  have h14 := test b live inv.cursor inv.size
  rw [if_neg (displacement_ne b.valid inside)] at h14
  let m15 := fallthrough base 14 t
  have l15 : Live p s base m15 15 := live.fallen rfl
  have ptr : m15.regs.get? .x15 = some (dest out q) :=
    (reg_fallen base 14 t _ (by decide) (by decide)).trans inv.pointer
  have cur : m15.regs.get? .x12 = some (displacement i) :=
    (reg_fallen base 14 t _ (by decide) (by decide)).trans inv.cursor
  have src : m15.regs.get? .x11 = some (source query q) :=
    (reg_fallen base 14 t _ (by decide) (by decide)).trans inv.source
  have h15 := op15 b l15 src cur
  let input := source query q + displacement i
  let m16 := writeAdvanced base 15 m15 .x17 input
  have l16 : Live p s base m16 16 := l15.written .x17 _ rfl rfl
  have src16 : m16.regs.get? .x17 = some input := read_written_same _ _ _ _ _ (by decide)
  have h16 := load_body b l16 src16 (.body i inside)
  have payload : mappedBytes (p.view m16) input 1 = q.payload i := inv.body i inside
  rw [payload] at h16
  let m17 := writeAdvanced base 16 m16 .x17 ((q.payload i).setWidth 64)
  have l17 : Live p s base m17 17 := l16.written .x17 _ rfl rfl
  have dest17 : m17.regs.get? .x15 = some (dest out q) := by
    simp (disch := decide) only [m17,m16,writeAdvanced,finishAt,prepared,read_put_other,ptr]
  have cur17 : m17.regs.get? .x12 = some (displacement i) := by
    simp (disch := decide) only [m17,m16,writeAdvanced,finishAt,prepared,read_put_other,cur]
  have h17 := op17 b l17 dest17 cur17
  let addr := dest out q + displacement i
  let m18 := writeAdvanced base 17 m17 .x16 addr
  have l18 : Live p s base m18 18 := l17.written .x16 _ rfl rfl
  have dest18 : m18.regs.get? .x16 = some addr := read_written_same _ _ _ _ _ (by decide)
  have val18 : m18.regs.get? .x17 = some ((q.payload i).setWidth 64) := by
    simp (disch := decide) only [m18,m17,writeAdvanced,finishAt,prepared,read_put_other,read_put]
  have grant : OutByte out addr := output_inside _ b.valid inside
  have h18 := byte_prefix b grant 18 l18 (word := (q.payload i).setWidth 64) (ptr := addr)
    (.Regidx 17) (.Regidx 16) 0 rfl (BitVec.add_zero _)
    (fun u regs => reg16 u _ (prep_read dest18 regs (by decide)))
    (fun u regs => reg17 u _ (prep_read val18 regs (by decide)))
  rw [observe18 _ _ _ dest18] at h18
  rw [show ((q.payload i).setWidth 64).truncate 8 = q.payload i by simp [BitVec.truncate_eq_setWidth]] at h18
  let m19 := storedByte 18 base (p.physical addr) (q.payload i) m18
  have l19 : Live p s base m19 19 := l18.byte_next b grant _ rfl
  have cur19 : m19.regs.get? .x12 = some (displacement i) := by
    simp (disch := decide) only [m19,m18,storedByte,byte_regs,writeAdvanced,finishAt,prepared,
      read_put_other,cur17]
  have h19 := op19 b l19 cur19
  rw [show displacement i + 1#64 = displacement (i+1) from displacement_next i] at h19
  let m20 := writeAdvanced base 19 m19 .x12 (displacement (i+1))
  have l20 : Live p s base m20 20 := l19.written .x12 _ rfl rfl
  have h20 := back b l20
  have mem : (jumpAdvanced base 20 m20 (sitePC base 14)).mem = (writeByte p t addr (q.payload i)).mem := rfl
  refine ⟨_, h14.append (h15.append (h16.append (h17.append (h18.append (h19.append h20))))),
    l20.jumped, ?_, mem⟩
  refine ⟨(inv.body.storeByte b grant (q.payload i)).transfer mem, ?_, ?_, ?_, ?_⟩
  all_goals simp (disch := decide) only [m20,m19,m18,m17,m16,m15,storedByte,byte_regs,writeAdvanced,
    jumpAdvanced,fallthrough,finishAt,prepared,read_put,read_put_other,inv.source,inv.pointer,inv.size]

theorem copyBody {p : Placement} {s t a : Machine} {base state query out stop : Address}
    {q : Request} {i n : Nat} (b : Boundary p s base state query out stop q)
    (live : Live p s base t 14) (inv : Invariant p t query out q i)
    (left : i+n=q.count) (same : t.mem = a.mem) :
    ∃ final, ClosedExecution base stop (PeerSafe p base state query out stop q) t
        (loopTrace base (source query q) (dest out q) i n) final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧
      final.mem = (fill q (writeByte p) (dest out q) i a n).mem := by
  induction n generalizing i t a with
  | zero =>
    have eq : displacement i = BitVec.ofNat 64 q.count := by rw [Nat.add_zero] at left; rw [left]; rfl
    have pre := test b live inv.cursor inv.size
    rw [if_pos eq] at pre
    obtain ⟨f, run, stable, status, mem⟩ := finish b 21 22 live.jumped 0 rfl rfl rfl (by decide) (by decide)
    exact ⟨f, pre _ _ run, stable, status, mem.trans same⟩
  | succ n ih =>
    obtain ⟨u, path, next, after, mem⟩ := one b live inv (by omega)
    have update : u.mem = (writeByte p a (dest out q + displacement i) (q.payload i)).mem :=
      mem.trans (byte_congr (p := p) (a := dest out q + displacement i) (v := q.payload i) same)
    obtain ⟨f, run, stable, status, memory⟩ := ih next after (by omega) update
    exact ⟨f, path _ _ run, stable, status, memory⟩


end Libp2p.KeyProto.RISCV64
