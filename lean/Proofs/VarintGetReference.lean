import Reference.VarintGet

namespace Libp2p.VarintGet

open EthLib.Networking.Encoding
open Varint (VarintError)

def boundedSplit (fuel : Nat) (input : List UInt8) : List UInt8 × List UInt8 :=
  let index := (input.take fuel).findIdx (·.toNat < Varint.continuation) + 1
  (input.take index, input.drop index)

def lex : Nat → List UInt8 → Except VarintError (List UInt8 × List UInt8)
  | _, [] => .error .unterminated
  | 0, _ :: _ => .error .tooLong
  | fuel + 1, b :: rest =>
    if b.toNat < Varint.continuation then .ok ([b], rest)
    else (lex fuel rest).map (fun (groups, tail) => (b :: groups, tail))

def upstreamLex (fuel : Nat) (input : List UInt8) :=
  let (head, tail) := boundedSplit fuel input
  (Varint.groups fuel head).map (fun groups => (groups, tail))

theorem lex_eq_upstream (fuel : Nat) (input : List UInt8) :
    upstreamLex fuel input = lex fuel input := by
  induction fuel generalizing input with
  | zero => cases input <;> rfl
  | succ fuel ih =>
    cases input with
    | nil => rfl
    | cons b rest =>
      by_cases stop : b.toNat < Varint.continuation
      · simp [upstreamLex, boundedSplit, List.findIdx_cons, Varint.groups, lex, stop, Except.map]
      · have agree := ih rest
        simp [upstreamLex, boundedSplit, List.findIdx_cons, Varint.groups, lex, stop,
          List.take_succ_cons, List.drop_succ_cons] at agree ⊢
        rw [← agree]
        generalize h : Varint.groups fuel _ = result
        cases result <;> rfl

theorem readVarint_lex (input : List UInt8) :
    Protobuf.readVarint input =
      match lex 10 input with
      | .error code => .error (.varint code)
      | .ok (bytes, tail) =>
        if 2 ^ 64 ≤ Varint.valueOf bytes then
          .error (.varint (.overflow (Varint.valueOf bytes)))
        else .ok (UInt64.ofNat (Varint.valueOf bytes), tail) := by
  rw [← lex_eq_upstream]
  simp only [upstreamLex, boundedSplit, Protobuf.readVarint, Varint.split, Varint.maxLength]
  cases h : Varint.groups 10 (List.take _ input) with
  | error code => rfl
  | ok bytes =>
    change (if 2 ^ 64 ≤ Varint.valueOf bytes then _ else _) = _
    by_cases overflow : 2 ^ 64 ≤ Varint.valueOf bytes
    · simp only [Except.map, if_pos overflow]
      rfl
    · simp only [Except.map, if_neg overflow]
      rfl

theorem lex_lengths (fuel : Nat) (xs gs tail : List UInt8)
    (parsed : lex fuel xs = .ok (gs, tail)) : xs.length = gs.length + tail.length := by
  induction fuel generalizing xs gs tail with
  | zero => cases xs <;> simp [lex] at parsed
  | succ fuel ih =>
    cases xs with
    | nil => simp [lex] at parsed
    | cons b rest =>
      by_cases stop : b.toNat < Varint.continuation
      · simp [lex, stop] at parsed
        rcases parsed with ⟨rfl, rfl⟩
        simp
        omega
      · simp only [lex, if_neg stop] at parsed
        cases sub : lex fuel rest with
        | error code => simp [sub, Except.map] at parsed
        | ok pair =>
          rcases pair with ⟨groups, suffix⟩
          simp [sub, Except.map] at parsed
          rcases parsed with ⟨rfl, rfl⟩
          have short := ih _ _ _ sub
          simp only [List.length_cons]
          omega

def adapt (slots : Nat) (xs : List UInt8) : Result :=
  match lex (slots + 1) xs with
  | .ok (groups, _) =>
    if Varint.valueOf groups < 128 ^ slots then
      .complete (Varint.valueOf groups) groups.length
    else .malformed
  | .error .unterminated =>
    match xs[slots]? with
    | none => .truncated
    | some b => if b = 128 ∨ b = 129 then .truncated else .malformed
  | .error _ => .malformed

private theorem zero_byte (b : UInt8) : b = 0 ↔ b.toNat = 0 := by
  constructor
  · rintro rfl
    rfl
  · intro n
    exact UInt8.toNat_inj.mp n

private theorem base_adapt (input : List UInt8) : scan 0 input = adapt 0 input := by
  cases input with
  | nil => rfl
  | cons b xs =>
    by_cases stop : b.toNat < 128
    · have isZero : (b.toNat % 128 < 1) ↔ b = 0 := by
        rw [Nat.mod_eq_of_lt stop, zero_byte]
        omega
      have under : b.toNat < Varint.continuation := stop
      by_cases zero : b = 0
      · subst b
        rfl
      · have noPayload := mt isZero.mp zero
        have not128 : b ≠ 128 := fun h => by subst b; exact (by decide : ¬ (128 : UInt8).toNat < 128) stop
        have not129 : b ≠ 129 := fun h => by subst b; exact (by decide : ¬ (129 : UInt8).toNat < 128) stop
        have nonzero : b.toNat % 128 ≠ 0 := by omega
        simp [scan, adapt, lex, under, Varint.valueOf, Varint.groupSize,
          Varint.payloadBits, zero, not128, not129, nonzero]
    · have under : ¬ b.toNat < Varint.continuation := stop
      have nz : b ≠ 0 := by
        intro h
        subst b
        exact stop (by decide)
      cases xs <;> simp [scan, adapt, lex, under, nz, Except.map]

private theorem step_adapt (slots : Nat) (b : UInt8) (xs : List UInt8)
    (agree : scan slots xs = adapt slots xs) :
    scan (slots + 1) (b :: xs) = adapt (slots + 1) (b :: xs) := by
  by_cases stop : b.toNat < 128
  · have under : b.toNat < Varint.continuation := stop
    have exp : 0 < 128 ^ slots := Nat.pow_pos (by decide)
    have bound : b.toNat < 128 ^ (slots + 1) := by
      rw [Nat.pow_succ]
      omega
    simp [scan, adapt, lex, under, stop, Varint.valueOf, Varint.groupSize,
      Varint.payloadBits, Nat.mod_eq_of_lt stop, bound]
  · have under : ¬ b.toNat < Varint.continuation := stop
    simp only [scan, if_neg stop, agree]
    cases parsed : lex (slots + 1) xs with
    | error code =>
      cases code <;> simp [adapt, lex, under, parsed, Except.map, padGroup]
      cases atSlot : xs[slots]? with
      | none => simp
      | some last =>
        by_cases allowed : last = 128 ∨ last = 129 <;> simp [allowed]
    | ok pair =>
      rcases pair with ⟨bytes, tail⟩
      have low : b.toNat % 128 < 128 := Nat.mod_lt _ (by decide)
      have bound : b.toNat % 128 + 128 * Varint.valueOf bytes < 128 ^ (slots + 1) ↔
          Varint.valueOf bytes < 128 ^ slots := by
        rw [Nat.pow_succ]
        omega
      simp [adapt, lex, under, parsed, Except.map, Varint.valueOf, Varint.groupSize,
        Varint.payloadBits, bound]
      split <;> rfl

theorem scan_eq_adapt (slots : Nat) (input : List UInt8) : scan slots input = adapt slots input := by
  induction slots generalizing input with
  | zero => exact base_adapt input
  | succ slots ih =>
    cases input with
    | nil => rfl
    | cons b rest => exact step_adapt slots b rest (ih rest)

theorem scan_eq_reference (input : List UInt8) : scan 9 input = reference input := by
  rw [scan_eq_adapt]
  unfold adapt reference
  rw [readVarint_lex]
  cases parsed : lex 10 input with
  | error code => cases code <;> rfl
  | ok pair =>
    rcases pair with ⟨bytes, tail⟩
    have size := lex_lengths 10 input bytes tail parsed
    change (if Varint.valueOf bytes < 2 ^ 63 then _ else _) = _
    by_cases wide : 2 ^ 64 ≤ Varint.valueOf bytes
    · have range : ¬ Varint.valueOf bytes < 2 ^ 63 := by omega
      simp only [if_pos wide, if_neg range]
    · have natural : (UInt64.ofNat (Varint.valueOf bytes)).toNat = Varint.valueOf bytes := by
        change Varint.valueOf bytes % 2 ^ 64 = _
        exact Nat.mod_eq_of_lt (by omega)
      simp only [if_neg wide, natural]
      rw [size, Nat.add_sub_cancel]

end Libp2p.VarintGet
