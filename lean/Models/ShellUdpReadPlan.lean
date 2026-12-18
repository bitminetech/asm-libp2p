import Reference.ShellUdpRead

namespace Libp2p.ShellUdpRead
open ShellSockaddr (Layout)

/-- Public reply information omits the datagram contents. -/
def Reply.shape (r : Reply) := (r.bytes.length, r.sender)

def schedule : Drain → List (Nat × Option ShellAddress.NativeValue)
  | .full => []
  | .stopped r => [r.shape]
  | .received r _ next => r.shape :: schedule next

inductive Plan (os : Layout) (read : Service) : Request → Drain → Prop
  | full (short : q.room < 2112) : Plan os read q .full
  | stop (space : 2112 ≤ q.room) (packet : r = read q.cursor)
      (bounded : r.bytes.length ≤ 2048) (invalid : senderAddress os r = none) :
      Plan os read q (.stopped r)
  | next (space : 2112 ≤ q.room) (packet : r = read q.cursor)
      (bounded : r.bytes.length ≤ 2048) (addr : senderAddress os r = some a)
      (next : Plan os read (advance q r.bytes.length) tail) :
      Plan os read q (.received r a tail)

def Footprint (q : Request) (d : Drain) :=
  let t := finalRequest d q
  Valid t ∧ t.extent = q.extent ∧ t.offset = q.offset ∧ t.index = q.index ∧
  t.socket = q.socket ∧ q.count ≤ t.count ∧ attempts d ≤ q.room / 64

end Libp2p.ShellUdpRead
