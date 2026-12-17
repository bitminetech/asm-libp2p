import Reference.MuxEndFrame
import Requirements.StreamKill
import Requirements.StreamRemoteFin

namespace Libp2p.MuxEndFrame

structure Valid (q : Request) : Prop where
  connection : 2008 ≤ q.connection ∧ q.connection % 8 = 0
  bound : q.connection + 1680 ≤ q.extent
  active : q.live ≠ 0 → q.live = 1 ∧ q.current = StreamFree.index q.kill.free ∧
    q.connection = StreamFree.conn q.kill.free ∧ q.kill.free.extent = q.extent
  row : q.live ≠ 0 → q.kill.reset.slot + 368 ≤ q.extent
  release : matched q → StreamKill.Valid q.kill
  reason : matched q → q.kill.failure.reason = 7
  cleared : matched q → q.kill.free.current = -1
  actions : finish q → StreamRemoteFin.Valid q.fin

/-- A missing current index has no liveness field. Otherwise the snapshot
comes from the selected row's 32-bit used field in the bounded stream table. -/
def Source (read : Word → Word) (read32 : Word → BitVec 32) (p : Word) (q : Request) :=
  read (conn p q+1464) = q.current ∧
  (if q.current = -1 then q.live = 0 else
    ∃ start count : Nat, read (p+1312) = word start ∧ read (p+1320) = word count ∧
      q.connection + 1680 ≤ start ∧ count ≤ 2^32 ∧ start + count*368 ≤ q.extent ∧
      q.current.toNat < count ∧
      q.live = word (read32 (p + word (start + q.current.toNat*368) + 4)).toNat ∧
      (q.live ≠ 0 → q.kill.reset.slot = start + q.current.toNat*368 ∧
        read (slot p q) = q.kill.free.generation + 4294967296 ∧
        q.kill.free.generation.toNat < 2^32 ∧ read (slot p q+8) = word q.kill.free.owner))

structure Inputs (read : Word → Word) (p request : Word) (q : Request) : Prop where
  connection : read (request+176) = word q.connection
  used : read (request+184) = q.live
  flags : q.live ≠ 0 → read (conn p q+1480) = q.flags
  selected : finish q → read request = StreamKill.slot q.kill

def Outcome (q : Request) :=
  (matched q → ¬finish q ∧ q.kill.failure.reason = 7 ∧ q.kill.free.current = -1 ∧ StreamKill.Outcome q.kill) ∧
  (finish q → StreamRemoteFin.Outcome q.fin) ∧
  (q.live = 0 → ¬matched q ∧ ¬finish q)

end Libp2p.MuxEndFrame
