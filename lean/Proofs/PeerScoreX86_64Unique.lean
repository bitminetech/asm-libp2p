import Proofs.PeerScoreX86_64Headers
namespace Libp2p.PeerScore.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Mem} {x y v : Word}
set_option maxRecDepth 24000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

open X86.SoftFloat
variable {a b d : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 28000000

inductive Point where
  | here (i : Fin 182)
  | index | parameters | pair | ip

def Point.offset : Point → Word
  | .here i => word offsets[i.val]!
  | .index => -29392
  | .parameters => -64
  | .pair => -29264
  | .ip => 768

private theorem fits (i : Fin 182) : offsets[i.val]! < 759 :=
  (show ∀ j : Fin 182, offsets[j.val]! < 759 by decide) i

private theorem offsetIndex (i : Fin 182) : offsets.idxOf offsets[i.val]! = i.val :=
  (show ∀ j : Fin 182, offsets.idxOf offsets[j.val]! = j.val by decide) i

private theorem siteValue (i : Fin 182) : (Point.here i).offset.toNat = offsets[i.val]! :=
  wordExact _ (Nat.lt_trans (fits i) (by decide))

theorem Point.unique {i j : Point} (eq : c.base + i.offset = c.base + j.offset) : i = j := by
  have same := congrArg (fun x => (x-c.base).toNat) eq
  dsimp only at same
  rw [BitVec.add_comm c.base,BitVec.add_sub_cancel,BitVec.add_comm c.base,BitVec.add_sub_cancel] at same
  cases i <;> cases j <;> try rfl
  · rename_i x y
    rw [siteValue,siteValue] at same
    have a := congrArg offsets.idxOf same
    dsimp only at a
    rw [offsetIndex,offsetIndex] at a
    exact congrArg Point.here (Fin.ext a)
  all_goals try
    rename_i x
    have fit := fits x
    rw [siteValue] at same
    simp [Point.offset] at same fit
    omega
  all_goals simp [Point.offset] at same

open PeerIdx.X86_64 in
private theorem indexStep {a b p} (h : ObservedStep p s t a) (j : ObservedStep p s u b) : t = u := by
  cases h with
  | exec _ _ fetch =>
    cases j with
    | exec _ _ fetch' => rw [Option.some.inj (fetch.symm.trans fetch')]

open PeerIdx.X86_64 in
private theorem indexUnique {es} {p : Val} (a : Retires p es s t) (b : Retires p es s u) :
    t = u := by
  induction a generalizing u with
  | done => cases b; rfl
  | next step _ ih =>
    cases b with
    | next step' tail =>
      rw [← indexStep step step'] at tail
      exact ih tail

open Params.X86_64 in
private theorem parametersStep {a b p} (h : ObservedStep p s t a) (j : ObservedStep p s u b) : t = u := by
  cases h with
  | exec _ _ fetch =>
    cases j with
    | exec _ _ fetch' => rw [Option.some.inj (fetch.symm.trans fetch')]

open Params.X86_64 in
private theorem parametersUnique {es} {p : Val} (a : Retires p es s t) (b : Retires p es s u) :
    t = u := by
  induction a generalizing u with
  | done => cases b; rfl
  | next step _ ih =>
    cases b with
    | next step' tail =>
      rw [← parametersStep step step'] at tail
      exact ih tail

open PeerTopicAt.X86_64 in
private theorem pairStep {a b p} (h : ObservedStep p s t a) (j : ObservedStep p s u b) : t = u := by
  cases h with
  | exec _ _ fetch =>
    cases j with
    | exec _ _ fetch' => rw [Option.some.inj (fetch.symm.trans fetch')]

open PeerTopicAt.X86_64 in
private theorem pairUnique {es} {p : Val} (a : Retires p es s t) (b : Retires p es s u) :
    t = u := by
  induction a generalizing u with
  | done => cases b; rfl
  | next step _ ih =>
    cases b with
    | next step' tail =>
      rw [← pairStep step step'] at tail
      exact ih tail

private theorem ipUnique {b stop es xs} {r : IpCount.X86_64.Rights}
    (a : IpCount.X86_64.FirstReturn r b stop s es t)
    (d : IpCount.X86_64.FirstReturn r b stop s xs u) : t = u := by
  induction a generalizing u xs with
  | done _ ret =>
    cases d with
    | done => rfl
    | next _ pre => exact False.elim (pre ret)
  | next _ pre _ f _ _ _ ih =>
    cases d with
    | done _ ret => exact False.elim (pre ret)
    | next _ _ _ g _ _ tail =>
      rw [← Option.some.inj (f.symm.trans g)] at tail
      exact ih tail

def Point.effect (rights : Rights) (c : Call) (s t : Cpu) : Point → Prop
  | .here i => step instructions[i.val]! s = t
  | .index => PeerIdx.X86_64.Run c.peerIndex s t
  | .parameters => Params.X86_64.Run c.params s t
  | .pair => PeerTopicAt.X86_64.Run c.cell s t
  | .ip => IpCount.X86_64.Run (ipRights rights) c.count s t c.a.peers c.a.q.entries

def Point.observations (c : Call) (s : Cpu) : Point → List Event
  | .here i => [.localStep (observationAt s i.val)]
  | .index => (PeerIdx.X86_64.callTrace c.peerIndex s).map Event.index
  | .parameters => (Params.X86_64.callTrace c.params s).map Event.parameters
  | .pair => (PeerTopicAt.X86_64.callTrace c.cell s).map Event.pair
  | .ip => (IpCount.X86_64.events c.count s c.a.peers c.a.q.entries).map Event.ip

theorem Point.det {i : Point} (a : i.effect rights c s t) (b : i.effect rights c s u) : t = u := by
  cases i <;> simp only [Point.effect] at a b
  · exact a.symm.trans b
  · exact indexUnique a b
  · exact parametersUnique a b
  · exact pairUnique a b
  · exact ipUnique a b

inductive Chain (rights : Rights) (c : Call) : Cpu → List Event → Cpu → Prop
  | done (s) : Chain rights c s [] s
  | next {s t u xs} (i : Point) (before : s.rip ≠ c.caller)
      (pc : s.rip = c.base + i.offset) (ran : i.effect rights c s t)
      (rest : Chain rights c t xs u) : Chain rights c s (i.observations c s ++ xs) u

variable {xs ys : List Event}

theorem Chain.append (a : Chain rights c s xs t) (b : Chain rights c t ys u) :
    Chain rights c s (xs ++ ys) u := by
  induction a with
  | done => exact b
  | next i pre pc run _ ih => rw [List.append_assoc];exact .next i pre pc run (ih b)

theorem Chain.unique (a : Chain rights c s xs t) (ra : t.rip = c.caller)
    (b : Chain rights c s ys u) (rb : u.rip = c.caller) : t = u ∧ xs = ys := by
  induction a generalizing u ys with
  | done =>
    cases b with
    | done => exact ⟨rfl,rfl⟩
    | next _ before => exact False.elim (before ra)
  | next i pre pc run _ ih =>
    cases b with
    | done => exact False.elim (pre rb)
    | next j _ pc' run' tail =>
      obtain rfl := Point.unique (pc.symm.trans pc')
      obtain rfl := Point.det run run'
      obtain ⟨rfl,rfl⟩ := ih ra tail rb
      exact ⟨rfl,rfl⟩

theorem Path.chain (e : Boundary rights c s) (lib : Linked rights c s) (a : Path rights c t xs u) : Chain rights c t xs u := by
  induction a with
  | append _ _ ha hb => exact ha.append hb
  | localSteps run =>
    induction run with
    | stop => exact .done _
    | next i pc _ _ _ _ _ ih =>
      exact .next (.here i) (fun eq => e.outside ⟨_,fits i,eq.symm.trans pc⟩) pc rfl ih
  | index boundary run =>
    have pc := boundary.pc
    rw [← List.append_nil (List.map Event.index _)]
    refine .next (.index) (fun eq => lib.indexOutside ⟨0,by decide,?_⟩) ?_ run (.done _)
    · simpa [word] using eq.symm.trans pc
    · simpa [Point.offset,Call.peerIndex,BitVec.sub_eq_add_neg] using pc
  | parameters boundary run =>
    have pc := boundary.pc
    rw [← List.append_nil (List.map Event.parameters _)]
    refine .next (.parameters) (fun eq => lib.parametersOutside ⟨0,by decide,?_⟩) ?_ run (.done _)
    · simpa [word] using eq.symm.trans pc
    · simpa [Point.offset,Call.params,BitVec.sub_eq_add_neg] using pc
  | pair boundary run =>
    have pc := boundary.pc
    rw [← List.append_nil (List.map Event.pair _)]
    refine .next (.pair) (fun eq => lib.pairOutside ⟨0,by decide,?_⟩) ?_ run (.done _)
    · simpa [word] using eq.symm.trans pc
    · simpa [Point.offset,Call.cell,BitVec.sub_eq_add_neg] using pc
  | ip boundary run =>
    have pc := boundary.entry
    rw [← List.append_nil (List.map Event.ip _)]
    refine .next (.ip) (fun eq => lib.ipOutside ⟨0,by decide,?_⟩) ?_ run (.done _)
    · simpa [word] using eq.symm.trans pc
    · simpa [Point.offset,Call.count,BitVec.sub_eq_add_neg] using pc

end Libp2p.PeerScore.X86_64
