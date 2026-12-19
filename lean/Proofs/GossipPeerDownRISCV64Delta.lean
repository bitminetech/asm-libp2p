import Proofs.GossipPeerDownRISCV64Slots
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



open VarintLength.RISCV64 (patchByte patchWord_mem_congr)
abbrev Byte := BitVec 8

def Delta (p : Mapping) (P : Address → Prop) (s t : Machine) :=
  ∀ a : Address, (∀ x, P x → a ≠ p.physical x) → t.mem[a.toNat]? = s.mem[a.toNat]?

variable {P Q : Address → Prop}
theorem Delta.refl (p : Mapping) (P : Address → Prop) (s : Machine) : Delta p P s s := fun _ _ => rfl

theorem Delta.chain (a : Delta p P s t) (b : Delta p Q t u)
    (inc : ∀ x, Q x → P x) : Delta p P s u :=
  fun k hk => (b k (fun x h => hk x (inc x h))).trans (a k hk)

theorem Delta.word (e : Boundary c p s) {m : Machine} (d : Delta p P m t)
    {a : Address} (ok : c.writable a) (inc : ∀ i < 8, P (address a i)) (v : Address) :
    Delta p P m (storeWord p t a v) := by
  intro x hx
  refine (ShellPollSet.RISCV64.patchWord_outside t (p.physical a) v x ?_).trans (d _ hx)
  exact fun j hj eq => hx _ (inc j hj) (eq.trans (e.contiguous _ ok j hj).symm)

theorem Delta.view (d : Delta p P s t) {a : Address} (away : ∀ x, P x → p.physical a ≠ p.physical x) :
    (p.view t).byteAt a = (p.view s).byteAt a := congrArg (fun x : Option Byte => x.getD 0) (d _ away)

theorem Delta.same (d : Delta p P s t) (eq : u.mem = t.mem) : Delta p P s u := by
  intro x hx; rw [eq];exact d _ hx

theorem Delta.outside (e : Boundary c p s) {m : Machine} (d : Delta p P m t)
    (inc : ∀ x, P x → c.owned x) {a : Address} (ha : c.protected a) :
    (p.view t).byteAt a = (p.view m).byteAt a := d.view fun x hx => e.apart x (inc x hx) _ ha

theorem keepImage (e : Boundary c p s) (d : Delta p P s t) (inc : ∀ a, P a → c.owned a) :
    ImageMapped (p.view t) c.base := by
  intro j hj
  have len : image.length ≤ executableExtent := by decide +kernel
  exact (Delta.outside e d inc (.inl (region_contains_offset _ e.textValid j
    (Nat.lt_of_lt_of_le hj len)))).trans (e.image _ hj)

theorem storeEq {m : Machine} (h : t.mem = m.mem) (a v : Word) (p : Mapping) :
    (storeWord p t a v).mem = (storeWord p m a v).mem :=
  VarintLength.RISCV64.patchWord_mem_congr _ _ _ _ h



theorem Delta.widen (h : Delta p P s t) (inc : ∀ x, P x → Q x) : Delta p Q s t :=
  fun a ha => h a (fun x hx => ha _ (inc x hx))



theorem Delta.read (e : Boundary c p s) {m : Machine} (d : Delta p P m t)
    (inc : ∀ x, P x → c.owned x) {a : Word} (here : c.readable a 8)
    (away : ∀ x, covers a 8 x → ¬P x) : loadWord p t a = loadWord p m a := by
  apply mapped_equal
  intro i hi
  apply d.view
  intro x hx
  exact e.noAlias x (inc _ hx) _ here i hi (fun eq => away x ⟨i,hi,eq.symm⟩ hx)

theorem spillDelta (e : Boundary c p s) (mem : t.mem = (spills c p s).mem) :
    Delta p c.stackBytes s t := by
  have d0 := Delta.refl p c.stackBytes s
  have d1 := Delta.word e d0 (a:=c.frame+56) (.inl (.inr (.inr (.inr (.inr (.inr rfl))))))
    (fun i hi => Or.inl (e.inFrame _ (.inr (.inr (.inr (.inr (.inr rfl))))) i hi)) (c.caller)
  have d2 := Delta.word e d1 (a:=c.frame+8) (.inl (.inl rfl))
    (fun i hi => Or.inl (e.inFrame _ (.inl rfl) i hi)) (c.a.time)
  have d3 := Delta.word e d2 (a:=c.frame+16) (.inl (.inr (.inl rfl)))
    (fun i hi => Or.inl (e.inFrame _ (.inr (.inl rfl)) i hi)) (c.a.scoring)
  have d4 := Delta.word e d3 (a:=c.frame+24) (.inl (.inr (.inr (.inl rfl))))
    (fun i hi => Or.inl (e.inFrame _ (.inr (.inr (.inl rfl))) i hi)) (word c.a.q.rows.length)
  have d5 := Delta.word e d4 (a:=c.frame+32) (.inl (.inr (.inr (.inr (.inl rfl)))))
    (fun i hi => Or.inl (e.inFrame _ (.inr (.inr (.inr (.inl rfl)))) i hi)) (c.a.cell)
  have d6 := Delta.word e d5 (a:=c.frame+40) (.inl (.inr (.inr (.inr (.inr (.inl rfl))))))
    (fun i hi => Or.inl (e.inFrame _ (.inr (.inr (.inr (.inr (.inl rfl))))) i hi)) (c.a.topic)
  exact d6.same mem

theorem keepData (e : Boundary c p s) {m : Machine} (h : Delta p c.stackBytes m t) :
    agrees c.a (loadWord p t) (loadWord p m) := by
  intro x hx
  exact Delta.read e h (fun _ => Or.inl) ⟨rfl,.inr (.inl hx)⟩
    (fun b hb hs => (e.independent _ hs).1 (e.geometry.withinState x hx b hb))

theorem outsideInput (e : Boundary c p s) (d : Delta p c.owned s t) {x : Word} (h : c.a.input x) :
    loadWord p t x = loadWord p s x := by
  apply mapped_equal
  intro i hi
  exact Delta.outside e d (fun _ => id) (.inr (.inl (e.geometry.withinInput x h _ ⟨i,hi,rfl⟩)))

theorem dropEntry (e : Boundary c p s) (h : Entered c p s t) (mem : t.mem = (spills c p s).mem) :
    PromiseDropPeer.RISCV64.Entry (c.forget p s) p t := by
  have data := keepData e (spillDelta e mem)
  have d := (spillDelta e mem).widen (Q:=c.owned) (fun _ => Or.inl)
  exact e.dropEnvironment _ h.stable d h.pc h.ra h.sp h.state h.req e.frameAlign
    e.geometry.promiseLayout ((data _ (.inr (.inl rfl))).trans e.inputs.header)
    ((outsideInput e d (.inl rfl)).trans e.inputs.id) (fun x hx => data x (.inr (.inr (.inl hx))))

end Libp2p.GossipPeerDown.RISCV64
