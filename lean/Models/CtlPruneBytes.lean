import Requirements.CtlPrune

namespace Libp2p.CtlPrune

def inputByte (q : Request) (j : Nat) := PbNext.byteAt q.toRequest ((fields q).start+j)
def rowByte (q : Request) (i j : Nat) := ((q.row i).name[j]?.getD 0).toBitVec

end Libp2p.CtlPrune
