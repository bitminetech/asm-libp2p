import Requirements.QuicEmitMemory

namespace Libp2p.QuicEmit

inductive Job where
  | reset (r : QReset.Input)
  | reserve (r : QEvent.Reservation)
  | handle
  | room (header : QRoom.Header)
  | consume (r : QEvent.Reservation) (t : ChunkTake.Request)

def Edge.job (q : Request) : Edge → Option Job
  | ⟨.resetCall,s⟩ => some (.reset (reset q s))
  | ⟨.openCall,s⟩ => some (.reserve (opening s))
  | ⟨.handleCall,_⟩ => some .handle
  | ⟨.roomCall _ _,s⟩ => some (.room s.header)
  | ⟨.writeCall h _,s⟩ => some (.reserve (writing q s h))
  | ⟨.takeCall h _,s⟩ => some (.consume (writing q s h) (take q s h))
  | ⟨.closeCall,s⟩ => some (.reserve (closing s))
  | _ => none

def Job.status : Job → Word
  | .reset r => QReset.status r
  | .reserve r => QEvent.status r
  | _ => 0

def Addresses.body (a : Addresses) (q : Request) (r : QEvent.Reservation) :=
  a.events q + word r.offset + 32

structure Invocation where
  base : Word
  back : Word
  stack : Word
  buffers : Addresses
  q : Request
  job : Job

def Invocation.first (v : Invocation) := match v.job with
  | .handle | .consume .. => v.buffers.state
  | _ => v.buffers.events v.q

def Invocation.third (v : Invocation) : Option Word := match v.job with
  | .reserve _ => some (v.buffers.args+16)
  | .handle => some (v.buffers.args+8)
  | .consume r _ => some (v.buffers.body v.q r)
  | _ => none

end Libp2p.QuicEmit
