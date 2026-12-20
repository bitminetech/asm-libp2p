import Proofs.MplexFrameRISCV64Ends
import Proofs.MplexFrameRISCV64Branch2
noncomputable section

namespace Libp2p.MplexFrame.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem chooseSignal (e : Boundary c p s) (h : At c p s t (c.base+332))
    (t0 : t.regs.get? .x10 = some (c.a.state))
    (t1 : t.regs.get? .x11 = some (c.a.input))
    (t4 : t.regs.get? .x14 = some (c.a.connection))
    (t3 : t.regs.get? .x13 = some (index c.a.q))
    (t5 : t.regs.get? .x15 = some (flag c.a.q)) :
    ∃ u, Segment c.base c.caller t (if (flag c.a.q).toNat < 5 then isResetEvents c ++ finValueEvents c ++ afterFinEvents c
        else isResetEvents c ++ rstValueEvents c) u ∧ At c p s u (c.base+352) ∧
      (view p u) = (view p t) ∧ u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x11 = some (c.a.input) ∧
      u.regs.get? .x14 = some (c.a.connection) ∧
      u.regs.get? .x13 = some (index c.a.q) ∧ u.regs.get? .x16 = some (signal c.a.q) := by
  by_cases fin : (flag c.a.q).toNat < 5
  · obtain ⟨a,ra,ha,ma,a0,a1,a3,a4⟩ := isResetNo e h t5 fin
    obtain ⟨b,rb,hb,mb,b0,b1,b3,b4,b6⟩ := finValue e ha (a0.trans t0) (a1.trans t1)
      (a3.trans t3) (a4.trans t4)
    obtain ⟨u,ru,hu,mu,u0,u1,u3,u4,u6⟩ := afterFinYes e hb
    rw [if_pos fin,signal,if_pos fin]
    exact ⟨u,(ra.append rb).append ru,hu,mu.trans (mb.trans ma),u0.trans b0,u1.trans b1,
      u4.trans b4,u3.trans b3,u6.trans b6⟩
  · obtain ⟨a,ra,ha,ma,a0,a1,a3,a4⟩ := isResetYes e h t5 (Nat.le_of_not_lt fin)
    obtain ⟨u,ru,hu,mu,u0,u1,u3,u4,u6⟩ := rstValue e ha (a0.trans t0) (a1.trans t1)
      (a3.trans t3) (a4.trans t4)
    rw [if_neg fin,signal,if_neg fin]
    exact ⟨u,ra.append ru,hu,mu.trans ma,u0,u1,u4,u3,u6⟩

theorem signalRoute (e : Boundary c p s) (env : Environment c p s) (ok : malformed c.a.q = false)
    (existingStream : flag c.a.q ≠ 0) (found : lookup c.a.q ≠ 0) (high : ¬(flag c.a.q).toNat < 3)
    (h : At c p s t (c.base+332)) (prev : indexedState c p s (project c.a (view p t)))
    (input : ReadOnly c.a (view p t)) (off : (view p t).read64 (c.frame+48) = word (offset c.a.q)) (slot : (view p t).read64 (c.frame+88) = lookup c.a.q)
    (t0 : t.regs.get? .x10 = some (c.a.state))
    (t1 : t.regs.get? .x11 = some (c.a.input))
    (t4 : t.regs.get? .x14 = some (c.a.connection))
    (t3 : t.regs.get? .x13 = some (index c.a.q))
    (t5 : t.regs.get? .x15 = some (flag c.a.q)) :
    ∃ u, Runs c p t (signalPath c) u ∧ At c p s u (c.base+736) ∧
      (result c p s).2 (project c.a (view p u)) := by
  obtain ⟨a,ra,ha,ma,a0,a1,a4,a3,a6⟩ := chooseSignal e h t0 t1 t4 t3 t5
  obtain ⟨b,rb,hb,mb,b0,b1,b3,b4⟩ := setSignal e ha a0 a1 a3 a4 a6
  rw [ma] at mb
  have rd : ReadOnly c.a (view p b) := by
    rw [mb]
    exact ReadOnly.set (i:=1480) e.geometry input (by decide) _
  have post : signaledState c p s (project c.a (view p b)) := ⟨_,prev,by rw [mb]⟩
  obtain ⟨d,rd',hd,md,d0,d3,d4,d6⟩ := signalLength e hb b0 b1 b3 b4 rd.length
  have clean : ¬malformed c.a.q = true := by rw [ok];decide
  by_cases empty : c.a.q.length = 0
  · obtain ⟨j,rj,hj,mj,j0,j3,j4⟩ := deferSignalNo e hd d6 empty
    rw [md] at mj
    rw [← mj] at post
    obtain ⟨u,ru,hu,done⟩ := endRoute e env ⟨ok,Nat.le_of_not_lt high,found,empty⟩ hj post
      (j0.trans d0) (j4.trans d4) (j3.trans d3)
      (by erw [mj,mb,savedField e _ _ 1480 88 (by decide) ⟨88,by decide,by decide,by decide,rfl⟩,slot])
      (by erw [mj,mb,savedField e _ _ 1480 48 (by decide) ⟨48,by decide,by decide,by decide,rfl⟩,off])
    simp only [signalPath,signalEvents,result,reference,if_neg clean,if_neg existingStream,
      if_neg found,if_neg high,if_pos empty]
    exact ⟨u,Runs.join (Runs.code (((ra.append rb).append rd').append rj)) ru,hu,done⟩
  · obtain ⟨u,ru,hu,mu⟩ := deferSignalYes e hd d6 empty
    rw [md] at mu
    rw [← mu] at post
    simp only [signalPath,signalEvents,result,reference,if_neg clean,if_neg existingStream,
      if_neg found,if_neg high,if_neg empty,List.append_nil]
    exact ⟨u,Runs.code (((ra.append rb).append rd').append ru),hu,post⟩

theorem payloadRoute (e : Boundary c p s) (ok : malformed c.a.q = false)
    (existingStream : flag c.a.q ≠ 0) (found : lookup c.a.q ≠ 0) (low : (flag c.a.q).toNat < 3)
    (h : At c p s t (c.base+312)) (prev : indexedState c p s (project c.a (view p t)))
    (input : ReadOnly c.a (view p t)) (t1 : t.regs.get? .x11 = some (c.a.input))
    (t4 : t.regs.get? .x14 = some (c.a.connection)) :
    ∃ u, Segment c.base c.caller t (payloadEvents c) u ∧ At c p s u (c.base+736) ∧
      (result c p s).2 (project c.a (view p u)) := by
  obtain ⟨a,ra,ha,ma,a4,a6⟩ := dataLength e h t1 t4 input.length
  have clean : ¬malformed c.a.q = true := by rw [ok];decide
  by_cases empty : c.a.q.length = 0
  · obtain ⟨b,rb,hb,mb,b4⟩ := hasDataNo e ha a6 empty
    obtain ⟨g,rg,hg,mg⟩ := dropIndex e hb (b4.trans a4)
    obtain ⟨u,ru,hu,mu⟩ := afterDataYes e hg
    simp only [payloadEvents,result,reference,if_neg clean,if_neg existingStream,if_neg found,
      if_pos low,if_pos empty]
    refine ⟨u,(((ra.append rb).append rg).append ru),hu,?_⟩
    rw [mu,mg,mb,ma]
    exact ⟨_,prev,rfl⟩
  · obtain ⟨u,ru,hu,mu⟩ := hasDataYes e ha a6 empty
    simp only [payloadEvents,result,reference,if_neg clean,if_neg existingStream,if_neg found,
      if_pos low,if_neg empty]
    refine ⟨u,ra.append ru,hu,?_⟩
    rw [mu,ma]
    exact prev

end Libp2p.MplexFrame.RISCV64
