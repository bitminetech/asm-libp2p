import Models.ShellAcceptPendingARM64WindowsAccess
import Proofs.ShellAddressARM64Equal
import Proofs.ShellAcceptPendingARM64WindowsAddress
namespace Libp2p.ShellAcceptPending.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 280000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


variable {q : Request}

theorem Held.combine (h : Held s u) (k : Kept u v) : Held s v := by

  exact ⟨fun j lo => (k.1 j (by omega) (by omega)).trans (h.1 j lo),
    fun j lo hi => (k.2.1 j lo hi).trans (h.2.1 j lo hi),k.2.2.trans h.2.2⟩

theorem cursor.keep (h : cursor s q u) (k : Kept u v) : cursor s q v := by
  obtain ⟨c,e,a⟩ := h
  exact ⟨(k.1 19 (by decide) (by decide)).trans c,
    (k.1 20 (by decide) (by decide)).trans e,
    (k.1 21 (by decide) (by decide)).trans a⟩


variable {p : Request} {old : Memory} {back : Word}

theorem accessEntry {u : State}
    (e : AccessGrant .windows (addressBase b) u) (live : u.status = .Running) (ip : u.pc = addressBase b) :
    ShellAddress.ARM64.Entry .windows (addressBase b) u :=
  ⟨e.loaded,live,ip,e.codeExtent,
    e.sourceRead,
    e.extentRead,
    e.outputWrite,
    e.sourceAligned,
    e.extentAligned,
    e.outputAligned,
    e.sourceExtent,
    e.lengthExtent,
    e.outputExtent,
    e.outputSource,
    e.outputLength,
    e.outputCode,
    e.outputReturn,
    e.returnAligned,
    e.returnExecutable,
    e.returnOutside,
    e.stackAligned⟩

theorem callValue (mem : u.mem = callMemory s m back)
    (arg0 : u.readReg64 .x0 = desc s)
    (arg1 : u.readReg64 .x1 = desc s+128) :
    ShellAddress.ARM64.value u = sourceValue s m := by
  rw [ShellAddress.ARM64.value,mem,arg0,arg1]
  rfl

theorem calleeKeep (h : ShellAddress.ARM64.Stable u v) : Kept u v := by

  have tp := congrArg State.tpidrEl0 h.environment
  refine ⟨?_,?_,tp⟩
  · intro j lo hi
    apply h.reg
    intro hit
    simp only [ShellAddress.ARM64.Scratch,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl|rfl|rfl|rfl <;> revert lo <;> decide
  · intro j _ _
    have same := congrArg (fun s => (State.readVReg128 s j).setWidth 64) h.environment
    exact same

theorem callGood (g : Good s q old m) : Good s q old (callMemory s m back) :=
  g

theorem callHeader (_e : Boundary b s q) (h : Header s p m) :
    Header s p (callMemory s m back) :=
  h

end Libp2p.ShellAcceptPending.ARM64.Windows
