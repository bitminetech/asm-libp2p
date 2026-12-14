import Proofs.MsProtoPutRISCV64Return

namespace Libp2p.MsProtoPut.RISCV64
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

theorem newline_inside {q : Request} {i : Nat} (out : Address) (v : Valid q) (hi : i = q.count) :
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
  [event base 15, event base 16, event base 17 (some (query + displacement i,1)),
   event base 18, event base 19 (some (ptr + displacement i,1)),
   event base 20, event base 21]

theorem one {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} {i : Nat} (b : Boundary p s base state query out stop q)
    (live : Live p s base t 15) (inv : Invariant p t query out q i) (inside : i < q.count) :
    ∃ u, Prefix p base stop state query out q t (roundTrace base (source query q) (dest out q) i) u ∧
      Live p s base u 15 ∧ Invariant p u query out q (i+1) ∧
      u.mem = (writeByte p t (dest out q + displacement i) (q.payload i)).mem := by
  have h15 := test b live inv.cursor inv.size
  rw [if_neg (displacement_ne b.valid inside)] at h15
  let m16 := fallthrough base 15 t
  have l16 : Live p s base m16 16 := live.fallen rfl
  have ptr : m16.regs.get? .x15 = some (dest out q) :=
    (reg_fallen base 15 t _ (by decide) (by decide)).trans inv.pointer
  have cur : m16.regs.get? .x12 = some (displacement i) :=
    (reg_fallen base 15 t _ (by decide) (by decide)).trans inv.cursor
  have src : m16.regs.get? .x11 = some (source query q) :=
    (reg_fallen base 15 t _ (by decide) (by decide)).trans inv.source
  have h16 := op16 b l16 src cur
  let input := source query q + displacement i
  let m17 := writeAdvanced base 16 m16 .x17 input
  have l17 : Live p s base m17 17 := l16.written .x17 _ rfl rfl
  have src17 : m17.regs.get? .x17 = some input := read_written_same _ _ _ _ _ (by decide)
  have h17 := load_body b l17 src17 (.body i inside)
  have payload : mappedBytes (p.view m17) input 1 = q.payload i := inv.body i inside
  rw [payload] at h17
  let m18 := writeAdvanced base 17 m17 .x17 ((q.payload i).setWidth 64)
  have l18 : Live p s base m18 18 := l17.written .x17 _ rfl rfl
  have dest18 : m18.regs.get? .x15 = some (dest out q) := by
    simp (disch := decide) only [m18,m17,writeAdvanced,finishAt,prepared,read_put_other,ptr]
  have cur18 : m18.regs.get? .x12 = some (displacement i) := by
    simp (disch := decide) only [m18,m17,writeAdvanced,finishAt,prepared,read_put_other,cur]
  have h18 := op18 b l18 dest18 cur18
  let addr := dest out q + displacement i
  let m19 := writeAdvanced base 18 m18 .x16 addr
  have l19 : Live p s base m19 19 := l18.written .x16 _ rfl rfl
  have dest19 : m19.regs.get? .x16 = some addr := read_written_same _ _ _ _ _ (by decide)
  have val19 : m19.regs.get? .x17 = some ((q.payload i).setWidth 64) := by
    simp (disch := decide) only [m19,m18,writeAdvanced,finishAt,prepared,read_put_other,read_put]
  have grant : OutByte out addr := output_inside _ b.valid inside
  have h19 := byte_prefix b grant 19 l19 (word := (q.payload i).setWidth 64) (ptr := addr)
    (.Regidx 17) (.Regidx 16) 0 rfl (BitVec.add_zero _)
    (fun u regs => reg16 u _ (prep_read dest19 regs (by decide)))
    (fun u regs => reg17 u _ (prep_read val19 regs (by decide)))
  rw [observe19 _ _ _ dest19] at h19
  rw [show ((q.payload i).setWidth 64).truncate 8 = q.payload i by simp [BitVec.truncate_eq_setWidth]] at h19
  let m20 := storedByte 19 base (p.physical addr) (q.payload i) m19
  have l20 : Live p s base m20 20 := l19.byte_next b grant _ rfl
  have cur20 : m20.regs.get? .x12 = some (displacement i) := by
    simp (disch := decide) only [m20,m19,storedByte,byte_regs,writeAdvanced,finishAt,prepared,
      read_put_other,cur18]
  have h20 := op20 b l20 cur20
  rw [show displacement i + 1#64 = displacement (i+1) from displacement_next i] at h20
  let m21 := writeAdvanced base 20 m20 .x12 (displacement (i+1))
  have l21 : Live p s base m21 21 := l20.written .x12 _ rfl rfl
  have h21 := back b l21
  have mem : (jumpAdvanced base 21 m21 (sitePC base 15)).mem = (writeByte p t addr (q.payload i)).mem := rfl
  refine ⟨_, h15.append (h16.append (h17.append (h18.append (h19.append (h20.append h21))))),
    l21.jumped, ?_, mem⟩
  refine ⟨(inv.body.storeByte b grant (q.payload i)).transfer mem, ?_, ?_, ?_, ?_⟩
  all_goals simp (disch := decide) only [m21,m20,m19,m18,m17,m16,storedByte,byte_regs,writeAdvanced,
    jumpAdvanced,fallthrough,finishAt,prepared,read_put,read_put_other,inv.source,inv.pointer,inv.size]

theorem copyBody {p : Placement} {s t a : Machine} {base state query out stop : Address}
    {q : Request} {i n : Nat} (b : Boundary p s base state query out stop q)
    (live : Live p s base t 15) (inv : Invariant p t query out q i)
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
    let m22 := jumpAdvanced base 15 t (sitePC base 22)
    have l22 : Live p s base m22 22 := live.jumped
    have ptr : m22.regs.get? .x15 = some (dest out q) :=
      (reg_jumped base 15 t _ _ (by decide) (by decide)).trans inv.pointer
    have cur : m22.regs.get? .x12 = some (displacement i) :=
      (reg_jumped base 15 t _ _ (by decide) (by decide)).trans inv.cursor
    have h22 := op22 b l22 ptr cur
    let addr := dest out q + displacement i
    let m23 := writeAdvanced base 22 m22 .x16 addr
    have l23 : Live p s base m23 23 := l22.written .x16 _ rfl rfl
    have h23 := constant_prefix b l23.stable l23.image 23 l23.pc (.Regidx 17) .x17 (by decide)
      rfl 10 rfl put17
    rw [observe_quiet _ _ _ (by decide)] at h23
    let m24 := writeAdvanced base 23 m23 .x17 10#64
    have l24 : Live p s base m24 24 := l23.written .x17 _ rfl rfl
    have ptr24 : m24.regs.get? .x16 = some addr := by
      simp (disch := decide) only [m24,m23,writeAdvanced,finishAt,prepared,read_put_other,read_put]
    have val24 : m24.regs.get? .x17 = some 10#64 := read_written_same _ _ _ _ _ (by decide)
    have grant : OutByte out addr := newline_inside out b.valid (by omega)
    have h24 := byte_prefix b grant 24 l24 (word := 10#64) (ptr := addr)
      (.Regidx 17) (.Regidx 16) 0 rfl (BitVec.add_zero _)
      (fun u regs => reg16 u _ (prep_read ptr24 regs (by decide)))
      (fun u regs => reg17 u _ (prep_read val24 regs (by decide)))
    rw [observe24 _ _ _ ptr24] at h24
    let m25 := storedByte 24 base (p.physical addr) 10 m24
    have l25 : Live p s base m25 25 := l24.byte_next b grant _ rfl
    obtain ⟨f, run, stable, status, mem⟩ := finish b 25 26 l25 0 rfl rfl rfl (by decide) (by decide)
    exact ⟨f, pre _ _ (h22 _ _ (h23 _ _ (h24 _ _ run))), stable, status,
      mem.trans (byte_congr (p := p) (a := addr) (v := 10) same)⟩
  | succ n ih =>
    obtain ⟨u, path, next, after, mem⟩ := one b live inv (by omega)
    have update : u.mem = (writeByte p a (dest out q + displacement i) (q.payload i)).mem :=
      mem.trans (byte_congr (p := p) (a := dest out q + displacement i) (v := q.payload i) same)
    obtain ⟨f, run, stable, status, memory⟩ := ih next after (by omega) update
    exact ⟨f, path _ _ run, stable, status, memory⟩


end Libp2p.MsProtoPut.RISCV64
