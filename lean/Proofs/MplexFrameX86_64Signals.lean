import Proofs.MplexFrameX86_64Ends
import Proofs.MplexFrameX86_64Branch2

namespace Libp2p.MplexFrame.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem chooseSignal (e : Boundary rights c s) (h : At c s t (c.base+435))
    (t0 : t.regs.rdi = c.a.state)
    (t1 : t.regs.rsi = c.a.input)
    (t4 : t.regs.r8 = c.a.connection)
    (t3 : t.regs.rcx = index c.a.q)
    (t5 : t.regs.r9 = flag c.a.q) :
    ∃ u, Segment rights c.base t (if (flag c.a.q).toNat < 5 then isResetEvents c ++ finValueEvents c ++ afterFinEvents c
        else isResetEvents c ++ rstValueEvents c) u ∧ At c s u (c.base+457) ∧
      (view u.mem) = (view t.mem) ∧ u.regs.rdi = c.a.state ∧
      u.regs.rsi = c.a.input ∧
      u.regs.r8 = c.a.connection ∧
      u.regs.rcx = index c.a.q ∧ u.regs.r10 = signal c.a.q := by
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

theorem signalRoute (e : Boundary rights c s) (env : Environment rights c s) (ok : malformed c.a.q = false)
    (existingStream : flag c.a.q ≠ 0) (found : lookup c.a.q ≠ 0) (high : ¬(flag c.a.q).toNat < 3)
    (h : At c s t (c.base+435)) (prev : indexedState c s (project c.a (view t.mem)))
    (input : ReadOnly c.a (view t.mem)) (off : (view t.mem).read64 (c.frame+48) = word (offset c.a.q)) (slot : (view t.mem).read64 (c.frame+88) = lookup c.a.q)
    (t0 : t.regs.rdi = c.a.state)
    (t1 : t.regs.rsi = c.a.input)
    (t4 : t.regs.r8 = c.a.connection)
    (t3 : t.regs.rcx = index c.a.q)
    (t5 : t.regs.r9 = flag c.a.q) :
    ∃ u, Runs rights c t (signalPath c) u ∧ At c s u (c.base+967) ∧
      (result c s).2 (project c.a (view u.mem)) := by
  obtain ⟨a,ra,ha,ma,a0,a1,a4,a3,a6⟩ := chooseSignal e h t0 t1 t4 t3 t5
  obtain ⟨b,rb,hb,mb,b0,b1,b3,b4⟩ := setSignal e ha a0 a1 a3 a4 a6
  rw [ma] at mb
  have rd : ReadOnly c.a (view b.mem) := by
    rw [mb]
    exact ReadOnly.set (i:=1480) e.geometry input (by decide) _
  have post : signaledState c s (project c.a (view b.mem)) := ⟨_,prev,by rw [mb]⟩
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

theorem payloadRoute (e : Boundary rights c s) (ok : malformed c.a.q = false)
    (existingStream : flag c.a.q ≠ 0) (found : lookup c.a.q ≠ 0) (low : (flag c.a.q).toNat < 3)
    (h : At c s t (c.base+402)) (prev : indexedState c s (project c.a (view t.mem)))
    (input : ReadOnly c.a (view t.mem)) (t1 : t.regs.rsi = c.a.input)
    (t4 : t.regs.r8 = c.a.connection) :
    ∃ u, Segment rights c.base t (payloadEvents c) u ∧ At c s u (c.base+967) ∧
      (result c s).2 (project c.a (view u.mem)) := by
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

end Libp2p.MplexFrame.X86_64
