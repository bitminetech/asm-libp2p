import Models.ShellListenARM64MacOSNetwork
import Proofs.ShellListenARM64MacOSClear
import Proofs.ShellListenARM64MacOSResult
import Proofs.ShellListenARM64MacOSReady
import Proofs.ShellListenARM64MacOSConvert
import Proofs.ShellListenARM64MacOSEncode
import Proofs.ShellListenARM64MacOSInstall
namespace Libp2p.ShellListen.ARM64.MacOS
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


variable {q : Request}


variable {fd err : Word} {j : Nat}

def Prepared (s : State) (q : Request) (m : Memory) :=
  Stable (Temporary s q) (clear5 s (initial s)) m

theorem Prepared.current (e : Boundary b s q) (p : Prepared s q m) :
    Good s q m m ∧ m.read64 (context s+32) = word q.count :=
  prepareFrame e (thenWrite (clear5Frame s q _) (widen p (fun _ hit => hit.elim Or.inl (fun ext => .inr (.inl ext)))))

theorem Prepared.safe (e : Boundary b s q) (p : Prepared s q m) :
    Stable (owned s q) s.mem m := (p.current e).1.stable

theorem Prepared.localWork (p : Prepared s q m) (temp : Stable (Workspace s) m n) :
    Prepared s q n := thenWrite p (widen temp (fun _ hit => .inl hit))

structure Arrived (b : Word) (s : State) (q : Request) (j : Nat) (v : State) : Prop where
  step : StateAt b s j v.mem v
  cur : cursor s q v
  prep : Prepared s q v.mem

structure Active (b : Word) (s : State) (q : Request) (fd : Word) (j : Nat) (v : State) : Prop extends Arrived b s q j v where
  socket : v.readReg64 (.gpr 24) = fd

theorem nameSpace (s : State) (x : Word) (hit : Contains (desc s) 132 x) : Workspace s x := by
  obtain ⟨⟨j,hj⟩,rfl⟩ := hit
  let k := j/8*8
  have low : k ≤ 128 := by unfold k;omega
  apply spaceSlot s (64+k) (by omega) (by omega)
  refine ⟨⟨j%8,by omega⟩,?_⟩
  change frame s+word 64+word j = frame s+word (64+k)+word (j%8)
  simp only [BitVec.add_assoc,word,← BitVec.ofNat_add]
  congr 2 <;> unfold k <;> omega

theorem afterReply {name : Bool} (p : Prepared s q u.mem) (reply : Reply s q name u t)
    (_stk : u.sp = frame s) : Prepared s q t.mem := by
  apply thenWrite p
  refine ⟨reply.perms,reply.readable,reply.writable,?_⟩
  intro x free
  apply reply.changes
  · exact fun _ hit => free (.inl (nameSpace s x hit))
  · exact fun hit => free (.inr (.inr hit))

theorem payload (s : State) (q : Request) (m : Memory) (b : Word) :
    Payload s m (bindSocketMem b s q m) := by
  exact fun _ _ => rfl

end Libp2p.ShellListen.ARM64.MacOS
