import Proofs.GossipPeerDownRISCV64Promise
import Proofs.GossipPeerDownRISCV64Delta
noncomputable section
namespace Libp2p.GossipPeerDown.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 put28)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}




open PromiseDropPeer (record capacity)
open PromiseDropPeer.RISCV64 (sweep Rows allRows)

def promiseBytes (c : Call) (x : Word) :=
  ∃ y, c.a.promise y ∧ covers y 8 x

theorem sweepDelta (e : Boundary c p s) {a : Word} {k : Nat}
    (rows : Rows (c.forget p s) a k) :
    Delta p (promiseBytes c) t (sweep (c.forget p s) p a k t) := by
  induction k generalizing a t with
  | zero => exact Delta.refl _ _ _
  | succ k ih =>
    rw [sweep]
    have first : c.a.promise a := rows.head
    have change : ∀ v, Delta p (promiseBytes c) t (storeWord p t a v) :=
      fun v => Delta.word e (Delta.refl _ _ _) (.inr (.inl first))
        (fun j hj => ⟨_,first,j,hj,rfl⟩) v
    split
    · exact (change PromiseDropPeer.vacant).chain (ih rows.tail) (fun _ => id)
    · exact ih rows.tail

theorem promOwned (x : Word) (hx : promiseBytes c x) : c.owned x := by
  obtain ⟨y,w,h⟩ := hx
  exact .inr ⟨y,.inl w,h⟩

theorem sweepKeep (e : Boundary c p s) (d : Delta p (promiseBytes c) t u)
    {x : Word} (ok : c.readable x 8) (outside : ¬c.a.promise x) :
    loadWord p u x = loadWord p t x := by
  apply Delta.read e d promOwned ok
  rintro a ⟨i,hi,rfl⟩ ⟨y,row,j,hj,eq⟩
  apply e.isolated y (.inr (.inl row)) x ok (fun eq => outside (eq ▸ row)) j hj i hi
  exact (congrArg p.physical eq).trans (e.contiguous y (.inr (.inl row)) j hj)

theorem keptSlots (e : Boundary c p s) (d : Delta p (promiseBytes c) t u)
    (h : Slots c p t cell topic k) : Slots c p u cell topic k := by
  have keep (x : Word) (hx : c.localWord x) : loadWord p u x = loadWord p t x := by
    apply sweepKeep e d (canRead (.inl hx))
    intro w
    have a := e.inFrame _ hx 0 (by decide)
    exact (e.independent _ (.inl a)).1
      (e.geometry.withinState x (.inr (.inr (.inl w))) _ ⟨0,by decide,rfl⟩)
  exact ⟨(keep (c.frame+56) (.inr (.inr (.inr (.inr (.inr rfl)))))).trans h.link,
    (keep (c.frame+8) (.inl rfl)).trans h.time,
    (keep (c.frame+16) (.inr (.inl rfl))).trans h.cfg,
    (keep (c.frame+24) (.inr (.inr (.inl rfl)))).trans h.left,
    (keep (c.frame+32) (.inr (.inr (.inr (.inl rfl))))).trans h.cellAt,
    (keep (c.frame+40) (.inr (.inr (.inr (.inr (.inl rfl)))))).trans h.topicAt⟩

theorem extend (h : Stable p s t) (z : PromiseDropPeer.RISCV64.Stable p t u)
    (init : ScoreInvalid.RISCV64.Initialized u) : Stable p s u := by
  refine ⟨?_,z.tags.trans h.tags,z.effects.trans h.effects,z.cycles.trans h.cycles,
    z.choices.trans h.choices,h.ordinary.trans z.ordinary,?_,fun _ => init⟩
  · intro i hi fc ms
    have smaller : PromiseDropPeer.RISCV64.volatile i = false := by
      cases i <;> first | rfl | contradiction
    exact (z.registers _ smaller).trans (h.registers _ hi fc ms)
  · rw [z.registers .fcsr rfl,z.registers .mstatus rfl];exact h.control

theorem resume (e : Boundary c p s) (h : Entered c p s t) (mem : t.mem = (spills c p s).mem) :
    ∃ u, PromiseDropPeer.RISCV64.Run (c.forget p s) t u ∧
      Live c p s u 15 ∧ u.regs.get? .x2 = some c.frame ∧ controls u = controls s ∧
      Delta p c.owned s u ∧ Slots c p u c.a.cell c.a.topic (word c.a.q.rows.length) ∧
      agrees c.a (loadWord p u) (drop c.a (loadWord p s)) ∧
      Pending c.a (loadWord p u) c.a.cell c.a.topic c.a.q.rows := by
  have entry := dropEntry e h mem
  obtain ⟨u,run,⟨_,post,hits⟩,⟨pc,stack,_,st⟩,init⟩ :=
    PromiseDropPeer.RISCV64.GossipDeparture.execution entry (h.stable.initialized e.gprs)
  have changed : Delta p (promiseBytes c) t u :=
    (sweepDelta (t:=t) e (allRows (c.forget p s))).same post
  have localD := spillDelta e mem
  have data := keepData e localD
  have d := (localD.widen (Q:=c.owned) (fun _ => Or.inl)).chain changed promOwned
  have out : agrees c.a (loadWord p u) (drop c.a (loadWord p s)) := by
    classical
    intro x hx
    rw [drop_spec]
    split
    · rename_i yes;exact hits x yes
    · rename_i no
      exact (sweepKeep e changed ⟨rfl,.inr (.inl hx)⟩ no).trans (data x hx)
  refine ⟨u,run.serial,⟨extend h.stable st init,keepImage e d (fun _ => id),pc⟩,stack,?_,d,
    keptSlots e changed (initial e mem),out,drop_preserves e.geometry e.inputs
      (outsideInput e d (.inr (.inl rfl))) ?_ out⟩
  · rw [← h.ctl,controls,controls,st.registers .fcsr rfl,st.registers .mstatus rfl]
  · have no : ¬c.a.promise c.a.scoring := by
      rintro ⟨j,hj,eq⟩
      have hd := e.geometry.promiseLayout.tableAfterHeader
      have ht := e.geometry.promiseLayout.tableFits
      have he := e.geometry.promiseLayout.stateSpan
      unfold PromiseDropPeer.stateFixedBytes at hd
      unfold PromiseDropPeer.capacity PromiseDropPeer.recordBytes at ht
      unfold Args.scoring Args.table record PromiseDropPeer.recordBytes word at eq
      unfold capacity at hj
      rw [BitVec.add_assoc,← BitVec.ofNat_add] at eq
      have cancel : ∀ a b d : Word, a+b = a+d → b=d := by intros; bv_omega
      have norm := congrArg BitVec.toNat (cancel _ _ _ eq)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at norm
      change 920 = _ at norm
      omega
    exact (sweepKeep e changed ⟨rfl,.inr (.inl (.inl rfl))⟩ no).trans (data _ (.inl rfl))

end Libp2p.GossipPeerDown.RISCV64
