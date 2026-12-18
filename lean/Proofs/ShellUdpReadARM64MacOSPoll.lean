import Models.ShellUdpReadARM64MacOSDispatch
import Proofs.ShellUdpReadARM64MacOSConvert
namespace Libp2p.ShellUdpRead.ARM64.MacOS
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 280000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


variable {τ : Word} {q : Request}


variable {p : Request} {old : Memory} {d : Reply}

theorem finish (e : Boundary τ b s q) (h : StateAt b s 180 m v)
    (good : Good τ s q old m) : finishRun τ b s q v old := by
  obtain ⟨u,path,h1,zero⟩ := okStep e good.stable h
  obtain ⟨t,exit,abi,status,mem⟩ := leave e h1 good.stable good.save
  refine ⟨t,singleAppend path exit,abi,status.trans zero,?_⟩
  rw [mem]
  exact ⟨good.same,good.stable.2.2.2⟩

def ExitPC (address : Option ShellSockaddr.AddressValue) :=
  if address.isSome then 140 else 180

def ContinueAfter (s : State) (p : Request) (d : Reply) (address : Option ShellSockaddr.AddressValue) (v : State) :=
  address.isSome = true → v.readReg64 (.gpr 23) = events s + word p.cursor ∧
    v.readReg64 (.gpr 24) = word d.bytes.length

theorem poll (e : Boundary τ b s q) (linked : Linked τ b s q)
    (partner : Partner s q p) (good : Good τ s q old m) (hdr : Header s p m)
    (h : StateAt b s 40 m v) (c : cursor s q v) (bound : d.bytes.length ≤ 2048)
    (next : Continue)
    (cont : ∀ x m t, StateAt b s (ExitPC (senderAddress .macos d)) m x → cursor s q x →
      ContinueAfter s p d (senderAddress .macos d) x →
      Good τ s q t m → Header s p m → next x t) :
    receiveOne τ b s q p d v old next := by
  have valid := partner.1
  have ext := partner.2.1
  have space := partner.2.2.2.2.1
  obtain ⟨y,guard,h1,c1,lo,hi⟩ := roomStep e good.stable h c valid hdr
  rw [if_neg (Nat.not_lt.mpr space)] at h1
  obtain ⟨u,path,call,g1,f1,held,c2,pos,stk⟩ := ready e good hdr ext space h1 c1 lo hi
  refine ⟨u,singleAppend guard path,call,?_⟩
  intro t reply
  obtain ⟨start,c3,ptr,g2,f2,unchanged⟩ :=
    returned e valid ext call g1 f1 held c2 pos stk bound reply
  refine ⟨unchanged,reply.copied,?_⟩
  have count := reply.count
  cases src : d.sender with
  | none =>
    simp only [src] at count
    obtain ⟨w,r,h2,c4,_,_⟩ := resultStep e g2.stable start c3 ptr (y:=result (t.readReg64 .x0)) rfl
    rw [if_pos count] at h2
    refine ⟨w,r,?_⟩
    simp only [src]
    apply cont w t.mem t.mem _ c4 _ g2 f2
    · simpa [ExitPC,senderAddress,src] using h2
    · simp [ContinueAfter,senderAddress,src]
  | some source =>
    simp only [src] at count
    obtain ⟨val,stored,lim⟩ := count
    obtain ⟨w,r,h2,c4,ptr1,len⟩ :=
      resultStep e g2.stable start c3 ptr (y:=word d.bytes.length) val
    have ok : (word d.bytes.length).toNat ≤ 2048 := by simp [word]; omega
    rw [if_neg (Nat.not_lt.mpr ok)] at h2
    obtain ⟨l,a,transfer,child,h3,c5,ptr2,len2,rc,g3,f3⟩ :=
      convert e linked partner g2 f2 h2 c4 ptr1 len stored lim
    obtain ⟨x,test,h4,c6,ptr3,len3⟩ := testStep e g3.stable h3 c5 ptr2 len2 rc
    refine ⟨w,r,?_⟩
    simp only [src]
    refine ⟨l,a,x,transfer,child,test,cont x a.mem _ ?_ c6 (fun _ => ⟨ptr3,len3⟩) g3 f3⟩
    cases decoded : ShellAddress.reference .macos source <;>
      simp [senderAddress,src,ExitPC,ShellAddress.status,decoded] at h4 ⊢ <;> exact h4

end Libp2p.ShellUdpRead.ARM64.MacOS
