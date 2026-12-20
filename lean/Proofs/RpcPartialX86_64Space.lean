import Proofs.RpcPartialX86_64Filter
import Proofs.RpcPartialX86_64ReserveCall
import Proofs.RpcPartialX86_64Reserve
import Models.RpcPartialX86_64Space
import Proofs.RpcPartialRoom

namespace Libp2p.RpcPartial.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}


theorem reserve (e : Boundary rights c s) (env : ActionEnvironment rights c s) (b : Bounded c.a.q.bytes.length f) (lim : f.topic.size ≤ 256)
    (h : At c s t (c.base+741)) (safe : Untouched c.a (view s.mem) (view t.mem)) (payload : Payload c.a.q c.frame (view t.mem) f) :
    ∃ v w u, Segment rights c.base t (reservationEvents c) v ∧ ActionRun rights c f v w ∧
      Segment rights c.base w (overflowEvents c) u ∧
      if ShellEvent.Fits (action c.a.q f) then
        At c s u (c.base+830) ∧ Untouched c.a (ShellEvent.appendRecord Arm64.Memory.write64 c.a.actions (action c.a.q f) (view s.mem)) (view u.mem) ∧ Payload c.a.q c.frame (view u.mem) f ∧ (view u.mem).read64 (c.frame+488) = c.a.dest
      else At c s u (c.base+1016) ∧ Untouched c.a (view s.mem) (view u.mem) ∧ u.regs.rax = 1#64 := by
  have g := e.geometry
  have data := initialData e
  have room := headerSize g
  have act : (c.a.actions,c.a.q.capacity) ∈ c.a.buffers := by simp [Args.buffers]
  have cap := Args.firstWord act (by omega)
  have offs := Args.access (i:=8) act (by omega)
  have len := Args.access (i:=16) act (by omega)
  obtain ⟨y,ry,hy,my,y0,y1⟩ := actionArgs e h offs ((safe.wordAt offs).trans data.first)
    len ((safe.wordAt len).trans data.count) payload.size
  obtain ⟨v,rv,hv,site,unt,byv⟩ := toReserve e hy y0 y1
  have addr : word c.a.q.first + word c.a.q.count + c.a.actions = c.a.dest := by
    rw [BitVec.add_comm _ c.a.actions,Args.dest,word,BitVec.ofNat_add]
  rw [addr,roundSize c.a.q f lim] at my
  have sy : Untouched c.a (view s.mem) (view y.mem) := by rw [my];exact (((safe.trans ((workspace e).write _ 488 (by decide) (by decide) (by decide) _)).trans ((workspace e).write _ 472 (by decide) (by decide) (by decide) _)).trans ((workspace e).write _ 480 (by decide) (by decide) (by decide) _))
  have sv := sy.trans unt
  have header : Header c.a (view v.mem).read64 :=
    ⟨(sv.wordAt cap).trans data.capacity,(sv.wordAt offs).trans data.first,(sv.wordAt len).trans data.count⟩
  have saved : Unchanged (view t.mem) (view y.mem) c.frame 464 ∧ (view y.mem).read64 (c.frame+488) = c.a.dest ∧
      (view y.mem).read64 (c.frame+472) = word (action c.a.q f).length ∧
      (view y.mem).read64 (c.frame+480) = 20 := by
    rw [my];exact roomSaved _ _ _ _ _
  obtain ⟨w,rw0,hw,res,bvw,mw⟩ := takeSpace e env hv site f (spaceValid g lim) header
    ((shield e byv 472 ⟨472,by decide,by decide,by decide,rfl⟩ (by decide)).trans saved.2.2.1) ((shield e byv 480 ⟨480,by decide,by decide,by decide,rfl⟩ (by decide)).trans saved.2.2.2)
  have next : Untouched c.a (ShellEvent.appendRecord Arm64.Memory.write64 c.a.actions (action c.a.q f) (view s.mem)) (view w.mem) := by rw [mw];exact sv.reserve _
  by_cases fits : ShellEvent.Fits (action c.a.q f)
  · rw [ShellEvent.status,if_pos fits] at res
    obtain ⟨u,ru,hu,mu⟩ := overflowNo e hw res rfl
    refine ⟨v,w,u,ry.append rv,rw0,ru,?_⟩
    rw [if_pos fits,mu]
    have keep : Unchanged (view y.mem) (view w.mem) c.frame 464 := by
      have st := (stay e byv 0 464 (by decide)).trans (stay e bvw 0 464 (by decide))
      simpa [word] using st
    exact ⟨hu,next,payload.keep lim b (saved.1.trans keep),
      (shield e bvw 488 ⟨488,by decide,by decide,by decide,rfl⟩ (by decide)).trans ((shield e byv 488 ⟨488,by decide,by decide,by decide,rfl⟩ (by decide)).trans saved.2.1)⟩
  · rw [ShellEvent.status,if_neg fits] at res
    obtain ⟨u,ru,hu,mu,status⟩ := overflowYes e hw res (by decide)
    refine ⟨v,w,u,ry.append rv,rw0,ru,?_⟩
    rw [if_neg fits,mu]
    rw [ShellEvent.appendRecord,if_neg fits] at next
    exact ⟨hu,next,status.trans res⟩

end Libp2p.RpcPartial.X86_64
