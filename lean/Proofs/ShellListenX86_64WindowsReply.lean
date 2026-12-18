import Models.ShellListenX86_64WindowsNetwork
import Proofs.ShellListenX86_64WindowsClear
import Proofs.ShellListenX86_64WindowsResult
import Proofs.ShellListenX86_64WindowsReady
import Proofs.ShellListenX86_64WindowsConvert
import Proofs.ShellListenX86_64WindowsEncode
import Proofs.ShellListenX86_64WindowsInstall
namespace Libp2p.ShellListen.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {q : Request}


variable {fd err : Word} {j : Nat}

def Prepared (s : Cpu) (q : Request) (m : Mem) :=
  Stable (Temporary s q) (clear5 s (initial s)) m

theorem Prepared.current (e : Boundary r b s q) (p : Prepared s q m) :
    Good s q m m ∧ m.readSize .q (context s+32) = word q.count :=
  prepareFrame e (thenWrite (clear5Frame s q _) (widen p (fun _ hit => hit.elim Or.inl (fun ext => .inr (.inl ext)))))

theorem Prepared.safe (e : Boundary r b s q) (p : Prepared s q m) :
    Stable (owned s q) s.mem m := (p.current e).1.stable

theorem Prepared.localWork (p : Prepared s q m) (temp : Stable (Workspace s) m n) :
    Prepared s q n := thenWrite p (widen temp (fun _ hit => .inl hit))

structure Arrived (b : Word) (s : Cpu) (q : Request) (j : Nat) (v : Cpu) : Prop where
  step : StateAt b s j v.mem v
  cur : cursor s q v
  prep : Prepared s q v.mem

structure Active (b : Word) (s : Cpu) (q : Request) (fd : Word) (j : Nat) (v : Cpu) : Prop extends Arrived b s q j v where
  socket : v.regs.r14 = fd

theorem nameSpace (s : Cpu) (x : Word) (hit : Region (desc s) 132 x) : Workspace s x := by
  obtain ⟨j,hj,rfl⟩ := hit
  let k := j/8*8
  have low : k ≤ 128 := by unfold k;omega
  apply spaceSlot s (48+k) (by omega) (by omega)
  refine ⟨j%8,by omega,?_⟩
  change frame s+word 48+word j = frame s+word (48+k)+word (j%8)
  simp only [BitVec.add_assoc,word,← BitVec.ofNat_add]
  congr 2 <;> unfold k <;> omega

theorem afterReply {name : Bool} (p : Prepared s q u.mem) (reply : Reply s q name u t)
    (stk : u.regs.rsp = link s) : Prepared s q t.mem := by
  apply thenWrite p
  intro x free
  apply reply.changes
  · exact fun _ hit => free (.inl (nameSpace s x hit))
  · rw [stk,link,BitVec.sub_add_cancel]
    rintro ⟨j,hj,rfl⟩
    apply free
    left
    let k := j/8*8
    have low : k ≤ 24 := by unfold k;omega
    refine spaceSlot s k (by omega) (by omega) _ ⟨j%8,by omega,?_⟩
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    have : j = k+j%8 := by unfold k;omega
    exact congrArg (fun n => frame s + word n) this

theorem payload (s : Cpu) (q : Request) (m : Mem) (b : Word) :
    Payload s m (bindSocketMem b s q m) := by
  have st : Stable (Region (link s) 8) m (bindSocketMem b s q m) :=
    (reflStable (Region (link s) 8) _).word (v:=bindSocketRet b) (p:=link s) (fun _ hit => hit)
  intro j hj
  apply st
  rintro ⟨i,hi,eq⟩
  have addr : desc s = link s+word 56 := by
    simp [link,desc,word,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rw [addr] at eq
  simp only [word,BitVec.add_assoc,BitVec.add_right_inj,← BitVec.ofNat_add] at eq
  have := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ofNat] at this
  omega

end Libp2p.ShellListen.X86_64.Windows
