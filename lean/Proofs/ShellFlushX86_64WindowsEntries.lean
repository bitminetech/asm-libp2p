import Proofs.ShellFlushX86_64WindowsHeader
namespace Libp2p.ShellFlush.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {q : ShellConnEvent.Request} {l : ShellDrop.Lease}


open ShellConnEvent
variable {x d err : Word} {sent code : Nat}

theorem notifyCall (e : Boundary r b s q l) (linked : Linked r b s q l)
    (safe : Stable (owned s q) s.mem u.mem)
    (space : 64 ≤ q.room) (fit : sent ≤ used s)
    (st : AtChild s (eventBase b) (b+237) x d err u)
    (p0 : u.regs.rdi = events s)
    (p1 : u.regs.rsi = desc s)
    (eq : u.mem = notifyArgs s m q (word sent) b)
    (head : Header s q l u.mem (sentEvent q sent).count) :
    ShellConnEvent.X86_64.Boundary (eventRights r) (eventBase b) u (sentEvent q sent) := by
  obtain ⟨ip,live,_,stk,back,_⟩ := st
  have g := linked.eventAccess u safe stk back p0 p1 sent fit space
  have valid := (reserved e.valid space sent 0).1

  obtain ⟨kind,handle,value⟩ := notifyFields eq
  rw [show (0 : Word) = 0#64 by rfl,BitVec.add_zero] at kind
  exact ⟨valid,
    g.codeImage,
    ip,
    live,
    g.code,
    g.branches,
    g.upper,
    g.query,
    g.state,
    g.retSlot,
    g.alignedQuery,
    g.alignedState,
    g.alignedStack,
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
    g.readReturn,
    g.write,
    g.canonicalRet,
    g.externalReturn,
    g.separate⟩

theorem dropCall (e : Boundary r b s q l) (linked : Linked r b s q l)
    (safe : Stable (owned s q) s.mem u.mem)
    (space : 64 ≤ q.room) (fit : sent ≤ used s)
    (st : AtChild s (dropBase b) (b+279) x d err u)
    (p0 : u.regs.rdi = context s)
    (p1 : u.regs.rsi = events s)
    (p2 : u.regs.rdx = desc s)
    (eq : u.mem = dropArgs s m (word code) b)
    (head : Header s q l u.mem (closedEvent q sent code).count) :
    ShellDrop.X86_64.Windows.Boundary r (dropBase b) u l (closedEvent q sent code) := by
  obtain ⟨ip,live,_,stk,back,_⟩ := st
  have g := linked.dropAccess u safe stk back p0 p1 p2 sent code fit space
  have valid := (reserved e.valid space sent code).2.2.1
  have error := dropFields eq
  rw [show (0 : Word) = 0#64 by rfl,BitVec.add_zero] at error
  have fields : ∀ a v, ShellDrop.X86_64.Windows.Field u l (closedEvent q sent code) a v → u.mem.readSize .q a = v := by
    intro a v h
    cases h <;> simp only [ShellDrop.X86_64.Windows.entry,ShellDrop.X86_64.Windows.events,ShellDrop.X86_64.Windows.errorPtr,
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
    g.codeImage,
    ip,
    live,
    g.code,
    g.targets,
    g.codeExtent,
    g.stackAlignment,
    g.retSlot,
    g.canonicalRet,
    g.externalReturn,
    g.retR,
    g.retX,
    g.apiCode,
    g.apiTarget,
    g.apiExtent,
    g.separate,
    g.stackExtent,
    g.linkW,
    g.linkR,
    g.shadow⟩

end Libp2p.ShellFlush.X86_64.Windows
