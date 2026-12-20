import Models.PeerScoreARM64Calls
namespace Libp2p.PeerScore.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


inductive Point where
  | here (i : Fin 139)
  | index | parameters | pair | ip

def Point.offset : Point → Word
  | .here i => word (4*i.val)
  | .index => -27584
  | .parameters => -80
  | .pair => -27456
  | .ip => 560

theorem Point.unique {i j : Point} (eq : c.base + i.offset = c.base + j.offset) : i = j := by
  have same := congrArg (fun x => (x-c.base).toNat) eq
  dsimp only at same
  rw [BitVec.add_comm c.base,BitVec.add_sub_cancel,BitVec.add_comm c.base,BitVec.add_sub_cancel] at same
  cases i <;> cases j <;> try rfl
  all_goals simp [Point.offset,word,BitVec.toNat_ofNat] at same ⊢
  all_goals first | omega | (apply Fin.ext;omega)

open PeerIdx.ARM64 in
private theorem indexStep {a b p} (h : ObservedStep p s t a) (j : ObservedStep p s u b) : t = u := by
  cases h with
  | exec _ fetch _ _ =>
    cases j with
    | exec _ fetch' _ _ => rw [Option.some.inj (fetch.symm.trans fetch')]

open PeerIdx.ARM64 in
private theorem indexUnique {es} {p : Program} (a : Retires p es s t) (b : Retires p es s u) :
    t = u := by
  induction a generalizing u with
  | done => cases b; rfl
  | next step _ ih =>
    cases b with
    | next step' tail =>
      rw [← indexStep step step'] at tail
      exact ih tail

open Params.ARM64 in
private theorem parametersStep {a b p} (h : ObservedStep p s t a) (j : ObservedStep p s u b) : t = u := by
  cases h with
  | exec _ fetch _ _ =>
    cases j with
    | exec _ fetch' _ _ => rw [Option.some.inj (fetch.symm.trans fetch')]

open Params.ARM64 in
private theorem parametersUnique {es} {p : Program} (a : Retires p es s t) (b : Retires p es s u) :
    t = u := by
  induction a generalizing u with
  | done => cases b; rfl
  | next step _ ih =>
    cases b with
    | next step' tail =>
      rw [← parametersStep step step'] at tail
      exact ih tail

open PeerTopicAt.ARM64 in
private theorem pairStep {a b p} (h : ObservedStep p s t a) (j : ObservedStep p s u b) : t = u := by
  cases h with
  | exec _ fetch _ _ =>
    cases j with
    | exec _ fetch' _ _ => rw [Option.some.inj (fetch.symm.trans fetch')]

open PeerTopicAt.ARM64 in
private theorem pairUnique {es} {p : Program} (a : Retires p es s t) (b : Retires p es s u) :
    t = u := by
  induction a generalizing u with
  | done => cases b; rfl
  | next step _ ih =>
    cases b with
    | next step' tail =>
      rw [← pairStep step step'] at tail
      exact ih tail

open IpCount.ARM64 in
private theorem ipStep {a b p} (h : ObservedStep p s a t) (j : ObservedStep p s b u) : t = u := by
  cases h with
  | retire _ _ fetch _ =>
    cases j with
    | retire _ _ fetch' _ => rw [Option.some.inj (fetch.symm.trans fetch')]

open IpCount.ARM64 in
private theorem ipUnique {es b} (a : ObservedRun b s es t) (d : ObservedRun b s es u) :
    t = u := by
  induction a generalizing u with
  | done => cases d; rfl
  | next step _ ih =>
    cases d with
    | next step' tail =>
      rw [← ipStep step step'] at tail
      exact ih tail

def Point.effect (c : Call) (s t : State) : Point → Prop
  | .here i => (program c.base).evalInst instructions[i.val] s = t
  | .index => PeerIdx.ARM64.Run c.peerIndex s t
  | .parameters => Params.ARM64.Run c.params s t
  | .pair => PeerTopicAt.ARM64.Run c.cell s t
  | .ip => IpCount.ARM64.Run c.count s t c.a.peers c.a.q.entries

def Point.observations (c : Call) (s : State) : Point → List Event
  | .here i => [.localStep (s.pc,accesses s instructions[i.val])]
  | .index => (PeerIdx.ARM64.callTrace c.peerIndex s).map Event.index
  | .parameters => (Params.ARM64.callTrace c.params s).map Event.parameters
  | .pair => (PeerTopicAt.ARM64.callTrace c.cell s).map Event.pair
  | .ip => (IpCount.ARM64.events c.count s c.a.peers c.a.q.entries).map Event.ip

theorem Point.det {i : Point} (a : i.effect c s t) (b : i.effect c s u) : t = u := by
  cases i <;> simp only [Point.effect] at a b
  · exact a.symm.trans b
  · exact indexUnique a b
  · exact parametersUnique a b
  · exact pairUnique a b
  · exact ipUnique a b

inductive Chain (c : Call) : State → List Event → State → Prop
  | done (s) : Chain c s [] s
  | next {s t u xs} (i : Point) (before : s.pc ≠ c.caller)
      (pc : s.pc = c.base + i.offset) (ran : i.effect c s t)
      (rest : Chain c t xs u) : Chain c s (i.observations c s ++ xs) u

variable {xs ys : List Event}

theorem Chain.append (a : Chain c s xs t) (b : Chain c t ys u) :
    Chain c s (xs ++ ys) u := by
  induction a with
  | done => exact b
  | next i pre pc run _ ih => rw [List.append_assoc];exact .next i pre pc run (ih b)

theorem Chain.unique (a : Chain c s xs t) (ra : t.pc = c.caller)
    (b : Chain c s ys u) (rb : u.pc = c.caller) : t = u ∧ xs = ys := by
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

theorem Path.chain (e : Boundary c s) (lib : Linked c s) (a : Path c t xs u) : Chain c t xs u := by
  induction a with
  | append _ _ ha hb => exact ha.append hb
  | localSteps run =>
    induction run with
    | stop => exact .done _
    | step i pc _ _ _ _ ih =>
      have span : 4*i.val < 556 := by omega
      exact .next (.here i) (fun eq => e.outside ⟨4*i.val,span,eq.symm.trans pc⟩) pc rfl ih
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
    have pc := boundary.start
    rw [← List.append_nil (List.map Event.ip _)]
    refine .next (.ip) (fun eq => lib.ipOutside ⟨0,by decide,?_⟩) ?_ run (.done _)
    · simpa [word] using eq.symm.trans pc
    · simpa [Point.offset,Call.count,BitVec.sub_eq_add_neg] using pc

end Libp2p.PeerScore.ARM64
