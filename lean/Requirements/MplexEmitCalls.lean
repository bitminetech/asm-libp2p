import Requirements.MplexEmitMemory

namespace Libp2p.MplexEmit

inductive Job where
  | header (r : Record)
  | consume (pos : Word) (t : ChunkTake.Request)

def Edge.job (q : Request) : Edge → Option Job
  | ⟨.resetCall,s⟩ => some (.header (reset q s))
  | ⟨.openCall,s⟩ => some (.header (opening q s))
  | ⟨.takeCall h _,s⟩ => some (.consume (payload q s h) (take q s h))
  | ⟨.writeCall h _,s⟩ => some (.header (writing q s h))
  | ⟨.closeCall,s⟩ => some (.header (closing q s))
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
  | .header _ => v.buffers.args+16

def Invocation.third (v : Invocation) := match v.job with
  | .header _ => 0
  | .consume pos _ => (v.buffers.output+pos) &&& (-8)

end Libp2p.MplexEmit
