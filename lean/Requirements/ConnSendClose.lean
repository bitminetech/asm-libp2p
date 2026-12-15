import Reference.ConnSendClose

namespace Libp2p.ConnSendClose

def Valid (q : Request) := ShellEvent.Valid q.action

def Inputs (load : Word → Word) (conn actions handle : Word) (q : Request) :=
  load (conn+8) = q.flags ∧
  load actions = word q.extent ∧ load (actions+8) = word q.offset ∧
  load (actions+16) = word q.count ∧ load handle = q.handle

def Outcome (q : Request) :=
  status q = 0 ∧
  ((updated q)[9] = true ↔ quic q ∨ ¬fits q) ∧
  (∀ i, i < 64 → i ≠ 9 → (updated q).getLsbD i = q.flags.getLsbD i) ∧
  (fits q → ShellEvent.newCount q.action = q.count + 24 ∧ cursor q + 24 ≤ q.extent)

end Libp2p.ConnSendClose
