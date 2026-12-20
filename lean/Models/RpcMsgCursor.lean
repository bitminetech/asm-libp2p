import Requirements.RpcMsg

namespace Libp2p.RpcMsg

def current (q : Request) (n : Nat) := field q.offset q.bytes n
def reply (q : Request) (n : Nat) := PbNext.reference (current q n)

def Args.chunk (a : Args) (pos : Nat) := (a.state + word (a.q.offset+pos)) &&& (-8)
def Args.cursor (a : Args) (pos : Nat) := a.state + word (a.q.offset+pos)

end Libp2p.RpcMsg
