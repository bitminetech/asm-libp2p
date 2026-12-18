import Proofs.ShellFlushARM64MacOSHeader
namespace Libp2p.ShellFlush.ARM64.MacOS
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


variable {τ : Word} {q : ShellConnEvent.Request} {l : ShellDrop.Lease}


open ShellConnEvent
variable {x d err : Word} {sent code : Nat}

theorem notifyCall (e : Boundary τ b s q l) (linked : Linked τ b s q l)
    (safe : Stable (owned τ s q) s.mem u.mem)
    (space : 64 ≤ q.room) (fit : sent ≤ used s)
    (st : AtChild s (eventBase b) (b+224) x d err u)
    (p0 : u.readReg64 .x0 = events s)
    (p1 : u.readReg64 .x1 = desc s)
    (eq : u.mem = notifyArgs s m q (word sent))
    (head : Header s q l u.mem (sentEvent q sent).count) :
    ShellConnEvent.ARM64.CallBoundary (eventBase b) u (sentEvent q sent) := by
  obtain ⟨ip,live,_,stk,back,_⟩ := st
  have g := linked.eventAccess u safe stk back p0 p1 sent fit space
  have valid := (reserved e.valid space sent 0).1

  obtain ⟨kind,handle,value⟩ := notifyFields eq
  rw [show (0 : Word) = 0#64 by rfl,BitVec.add_zero] at kind
  exact ⟨g.code,
    g.codeExtent,
    ip,
    live,
    valid,
    by rw [p0]; exact head.extent,
    by rw [p0]; exact head.offset,
    by rw [p0]; exact head.countWord,
    by rw [p1]; exact kind,
    by rw [p1]; exact handle,
    by rw [p1]; exact value,
    g.readExtent,
    g.readOffset,
    g.readCount,
    g.readKind,
    g.readHandle,
    g.readValue,
    g.write,
    g.stateSpan,
    g.stateAlignment,
    g.queryExtent,
    g.stackAlignment,
    g.queryAlignment,
    g.separate,
    g.returnOutsideLeaf,
    g.returnExecutable,
    g.returnAlignment⟩

theorem dropCall (e : Boundary τ b s q l) (linked : Linked τ b s q l)
    (safe : Stable (owned τ s q) s.mem u.mem)
    (space : 64 ≤ q.room) (fit : sent ≤ used s)
    (st : AtChild s (dropBase b) (b+264) x d err u)
    (p0 : u.readReg64 .x0 = context s)
    (p1 : u.readReg64 .x1 = events s)
    (p2 : u.readReg64 (.gpr 2) = desc s)
    (eq : u.mem = dropArgs s m (word code))
    (head : Header s q l u.mem (closedEvent q sent code).count) :
    ShellDrop.ARM64.MacOS.Boundary (dropBase b) u l (closedEvent q sent code) := by
  obtain ⟨ip,live,_,stk,back,_⟩ := st
  have g := linked.dropAccess u safe stk back p0 p1 p2 sent code fit space
  have valid := (reserved e.valid space sent code).2.2.1
  have error := dropFields eq
  rw [show (0 : Word) = 0#64 by rfl,BitVec.add_zero] at error
  have fields : ∀ a v, ShellDrop.ARM64.MacOS.Field u l (closedEvent q sent code) a v → u.mem.read64 a = v := by
    intro a v h
    cases h <;> simp only [ShellDrop.ARM64.MacOS.entry,ShellDrop.ARM64.MacOS.events,ShellDrop.ARM64.MacOS.errorPtr,
      p0,p1,p2,closedEvent]
    · exact head.extent
    · exact head.offset
    · exact head.countWord
    · exact head.handle
    · exact error
    · exact head.socket
  exact ⟨valid,
    rfl,
    e.lease,
    g.entryBounds,
    g.listBounds,
    g.errorBounds,
    g.independent,
    g.inputFree,
    g.stackFree,
    g.distinct,
    fields,
    g.read,
    g.write,
    g.code,
    ip,
    live,
    g.codeExtent,
    g.stackAlignment,
    g.returnExecutable,
    g.returnAlignment,
    g.returnOutside,
    g.apiCode,
    g.apiAligned,
    g.apiExtent,
    g.separate,
    g.stackExtent,
    g.stack⟩

end Libp2p.ShellFlush.ARM64.MacOS
