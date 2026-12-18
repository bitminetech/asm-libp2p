import Requirements.YamuxEmitMemory

namespace Libp2p.YamuxEmit

inductive Job where
  | header (r : Record)
  | consume (pos : Word) (t : ChunkTake.Request)

def Edge.job (q : Request) : Edge → Option Job
  | ⟨.resetCall,s⟩ => some (.header (.reset (s.pos q)))
  | ⟨.openCall,s⟩ => some (.header (opening q s))
  | ⟨.updateCall,s⟩ => some (.header (grant q s))
  | ⟨.takeCall h _,s⟩ => some (.consume (s.pos q) (take q s h))
  | ⟨.writeCall h _,s⟩ => some (.header (writing q s h))
  | ⟨.closeCall,s⟩ => some (.header (.finish (s.pos q)))
  | _ => none

structure Invocation where
  base : Word
  back : Word
  stack : Word
  buffers : Addresses
  q : Request
  job : Job

def Invocation.first (v : Invocation) := match v.job with
  | .consume .. => v.buffers.state
  | .header _ => v.buffers.args

def Invocation.second (v : Invocation) := match v.job with
  | .consume .. => v.buffers.args
  | .header _ => v.buffers.args+8

def Invocation.third (v : Invocation) := match v.job with
  | .header _ => v.buffers.args+16
  | .consume pos _ => v.buffers.body pos

end Libp2p.YamuxEmit
