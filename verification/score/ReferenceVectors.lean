import Lean
import Reference.PeerScore

open Libp2p.PeerScore

private def one : Word := 0x3ff0000000000000
private def two : Word := 0x4000000000000000
private def half : Word := 0x3fe0000000000000
private def neg : Word := 0xbff0000000000000
private def values : Array Word := #[
  0, 0x8000000000000000, one, two, half, neg, 1, 0x0010000000000000,
  0x3ff0000000000001, 0x3fefffffffffffff, 0x7fefffffffffffff,
  0x7ff0000000000000, 0xfff0000000000000, 0x7ff800000000002a, 0x7ff000000000002b]
private def times : Array Word := #[
  0, 1, 10, 11, 17, 0x1fffffffffffff, 0x20000000000001,
  0x7fffffffffffffff, 0x8000000000000000, 0x8000000000000401, -1]

private def sample (mode : Nat) (x now : Word) : Request :=
  let key : Libp2p.IpCount.Key := ⟨7, 9, 4⟩
  let entries : List Libp2p.IpCount.Entry :=
    [⟨1, key⟩, ⟨1, key⟩, ⟨2, key⟩, ⟨1, ⟨7,9,6⟩⟩, ⟨1, ⟨7,10,4⟩⟩]
  let topic := fun i =>
    if i = 0 then
      Topic.mk (if mode = 2 then 0 else 1) (if mode = 3 then 1 else 3)
        (if mode = 4 then x else half) (if mode = 5 then x else one)
        (if mode = 6 then 0 else if mode = 7 then 3 else 1)
        (if mode = 8 then x else if mode = 9 then two else 0x43f0000000000000)
        (if mode = 10 then x else half) (if mode = 11 then x else neg)
        (if mode = 12 then x else two) 10 (if mode = 13 then x else neg)
        (if mode = 14 then x else neg) (if mode = 15 then 1 else 3)
        (if mode = 16 then 12 else 0) (if mode = 17 then x else one)
        (if mode = 18 then x else half) (if mode = 19 then x else one)
        (if mode = 20 then x else half)
    else Topic.mk 1 2 one one 10 two half neg one 10 neg neg 0 0 two one half 0
  ⟨if mode = 0 then 0 else 1, now, if mode = 1 then 0 else if mode % 3 = 0 then 1 else 2, topic,
    if mode = 21 then x else if mode = 22 then two else 0,
    if mode = 23 then x else one, if mode = 24 then x else half,
    key, entries, if mode = 25 then 2 else if mode = 26 then 3 else 1,
    if mode = 27 then x else neg, if mode = 28 then x else two,
    if mode = 29 then x else one, if mode = 30 then x else neg⟩

private def run (p : Profile) : IO UInt64 := do
  let mut h : UInt64 := 14695981039346656037
  for mode in [:31] do
    for now in times do
      for x in values do
        let (status, result) := reference p (sample mode x now)
        unless status == 0 do throw <| IO.userError "score status"
        h := (h ^^^ result.toNat.toUInt64) * 1099511628211
  return h

def main : IO Unit := do
  let jobs ← [Libp2p.BehaviourPenalty.Profile.arm64, .x86_64, .riscv64].mapM fun p => IO.asTask (run p)
  for job in jobs, expected in ([11355793616107520487,11355793616107520487,10238758007024747482] : List UInt64) do
    let h ← IO.ofExcept job.get
    unless h == expected do throw <| IO.userError s!"score digest {h}, expected {expected}"
  IO.println "PASS PeerScore 5115 reference cases per profile"
