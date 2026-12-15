import Reference.StreamRemoteFin

namespace Libp2p.StreamRemoteFin

def Valid (q : Request) := ShellEvent.Valid q.action

def Inputs (load : Word → Word) (stream actions handle : Word) (q : Request) :=
  load (stream+24) = q.flags ∧ load (stream+32) = q.kind ∧
  load actions = word q.extent ∧ load (actions+8) = word q.offset ∧
  load (actions+16) = word q.count ∧ load handle = q.handle

def Outcome (q : Request) :=
  (status q = 1 ↔ ¬closed q ∧ needEOF q ∧ ¬fits q) ∧
  (status q = 0 ∨ status q = 1) ∧
  (status q ≠ 0 → ∀ (M : Type) (w : M → Word → Word → M) s a m, reference w s a q m = m) ∧
  (updated q = ((q.flags ||| 64) ||| (if q.flags[4] then 256 else 0)) |||
    (if q.kind = 0 ∨ q.kind = 1 then 8 else 0)) ∧
  (fits q → ShellEvent.newCount q.action = q.count + 24 ∧ cursor q + 24 ≤ q.extent)

end Libp2p.StreamRemoteFin
