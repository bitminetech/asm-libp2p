import Requirements.QuicEmitCalls

namespace Libp2p.QuicEmit

def packed (v : Invocation) (load : Word → Word) (input : Word) :=
  match v.job with
  | .reset r => load input = r.stream
  | .reserve r => load input = r.request.kind ∧ load (input+8) = r.request.size
  | .handle => load input = word v.q.slot
  | .room _ => True
  | .consume _ r => load input = r.heap.offset ∧ load (input+8) = r.limit ∧
    load (input+16) = word r.slot ∧ load (input+24) = word r.shift

def reply (v : Invocation) (load : Word → Word) (out : Word) :=
  match v.job with
  | .reserve r => r.enough → load out = word r.offset
  | .handle => load out = v.q.tag
  | .room h => load v.buffers.args = QRoom.reference h
  | _ => True

def updated {M : Type} (w : Writer M) (v : Invocation) (m : M) :=
  let a := v.buffers
  match v.job with
  | .reset r => if r.fits then emit w (a.events v.q) 0 m (.reset r) else m
  | .reserve r => reserved w (a.events v.q) r m
  | .handle | .room _ => m
  | .consume r t => w.consume m (a.body v.q r) t

def incoming {M : Type} (w : Writer M) (a : Addresses) (q : Request) (m : M) (e : Edge) :=
  match e.op with
  | .handleCall => w.store (publish w (a.events q) (opening e.cursor) m)
      (a.pos q e.cursor+16) q.conn
  | .takeCall h _ => payload w a q e.cursor h m
  | _ => m

end Libp2p.QuicEmit
