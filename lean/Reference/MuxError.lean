import Reference.ConnClose

namespace Libp2p.MuxError

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64
abbrev Byte := BitVec 8
abbrev Request := ConnClose.Request
abbrev offset := ConnClose.offset

/-- A mux protocol failure is reported with LIBP2P_REASON_CLOSED. -/
def request (q : Request) : ConnClose.Request :=
  {q with close := {q.close with reason := 7}}

def reference {M : Type} (close : ConnClose.Request → M → Word × M)
    (q : Request) (m : M) := close (request q) m

end Libp2p.MuxError
