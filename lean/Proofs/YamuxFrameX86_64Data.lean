import Proofs.YamuxFrameX86_64Ends
import Proofs.YamuxFrameX86_64Branch2
import Proofs.YamuxFrameX86_64Branch5

namespace Libp2p.YamuxFrame.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem resultFound (c : Call) (s : Cpu) (ok : selecting c.a.q)
    (good : lookup c.a.q ≠ -1) :
    (result c s).2 = selected (effects c) c.a.state c.a.q (chosenState c s) := by
  obtain ⟨v,k,w⟩ := ok
  have ne : kind c.a.q ≠ pingKind := BitVec.ne_of_lt k
  have no : ¬(pingKind ≤ kind c.a.q ∨ wire c.a.q = 0) := by
    rintro (g|h)
    · exact (BitVec.not_le.mpr k) g
    · exact w h
  simp only [result,reference,v,ne_eq,not_true_eq_false,if_false,if_neg ne,if_neg no,if_neg good]
  rfl

theorem absentRoute (e : Boundary rights c s) (ok : selecting c.a.q) (good : lookup c.a.q ≠ -1) (miss : lookup c.a.q = 0)
    (h : At c s t (c.base+1002)) (t4 : t.regs.r8 = c.a.connection)
    (prev : flaggedState c s (project c.a (view t.mem)))
    (size : (view t.mem).read64 (c.frame+40) = amount c.a.q) (ty : (view t.mem).read64 (c.frame+104) = kind c.a.q) :
    ∃ u, Runs rights c t (absentPath c) u ∧ At c s u (c.base+1254) ∧
      (result c s).2 (project c.a (view u.mem)) := by
  obtain ⟨a,ra,ha,ma,a4⟩ := dropIndex e h t4
  obtain ⟨b,rb,hb,mb,b4,b6⟩ := getType e ha a4 (by erw [ma,savedField e _ _ 1464 104 (by decide) ⟨104,by decide,by decide,by decide,rfl⟩,ty])
  rw [resultFound _ _ ok good]
  simp only [selected,if_pos miss]
  by_cases data : kind c.a.q = 0
  · obtain ⟨d,rd,hd,md,d4⟩ := noLengthNo e hb b6 data
    obtain ⟨f,rf,hf,mf⟩ := dropLength e hd (d4.trans b4) (by erw [md,mb,ma,savedField e _ _ 1464 40 (by decide) ⟨40,by decide,by decide,by decide,rfl⟩,size])
    obtain ⟨u,ru,hu,mu⟩ := afterAbsentYes e hf
    simp only [absentPath,if_pos data]
    exact ⟨u,(Runs.code ((ra.append rb).append rd)).join (Runs.code (rf.append ru)),hu,
      by rw [mu,mf,md,mb,ma];exact ⟨_,⟨_,prev,rfl⟩,rfl⟩⟩
  · obtain ⟨u,ru,hu,mu⟩ := noLengthYes e hb b6 data
    simp only [absentPath,if_neg data,List.append_nil]
    exact ⟨u,Runs.code ((ra.append rb).append ru),hu,by rw [mu,mb,ma];exact ⟨_,prev,rfl⟩⟩

theorem dataRoute (e : Boundary rights c s) (env : Environment rights c s) (ok : found c.a.q) (data : kind c.a.q = 0)
    (h : At c s t (c.base+487)) (prev : indexedState c s (project c.a (view t.mem)))
    (arg : ReadOnly c.a (view t.mem))
    (slot : (view t.mem).read64 (c.frame+88) = lookup c.a.q) (off : (view t.mem).read64 (c.frame+48) = word (offset c.a.q))
    (t0 : t.regs.rdi = c.a.state) (t3 : t.regs.rcx = index c.a.q)
    (t4 : t.regs.r8 = c.a.connection) (t5 : t.regs.r9 = c.a.row) (t6 : t.regs.r10 = amount c.a.q) :
    ∃ u, Runs rights c t (dataPath c) u ∧ At c s u (c.base+1254) ∧
      (result c s).2 (project c.a (view u.mem)) := by
  have source := env.window ok data _ prev
  obtain ⟨a,ra,ha,ma,a0,a3,a4,a6,a7⟩ := getWindow e h t0 t3 t4 t5 t6 source.fits source.value
  rw [resultFound _ _ ok.1 ok.2.1]
  simp only [selected,if_neg ok.2.2,if_pos data]
  by_cases bad : c.a.q.receive < amount c.a.q
  · obtain ⟨b,rb,hb,mb⟩ := enoughNo e ha a7 a6 bad
    obtain ⟨d,rd,hd,md⟩ := overflowYes e hb
    rw [mb,ma] at md
    rw [← md] at arg prev
    obtain ⟨u,ru,hu,post⟩ := failRoute e (env.overflow ok data bad) hd prev arg.selected
    simp only [dataPath,if_pos bad]
    exact ⟨u,(Runs.code (ra.append rb)).join ((Runs.code rd).join ru),hu,post⟩
  have le : amount c.a.q ≤ c.a.q.receive := BitVec.not_lt.mp bad
  obtain ⟨b,rb,hb,mb,b0,b3,b4,b6⟩ := enoughYes e ha a7 a6 le
  obtain ⟨d,rd,hd,md,d0,d3,d4,d6⟩ := setLength e hb (b0.trans a0) (b3.trans a3) (b4.trans a4) (b6.trans a6)
  rw [mb,ma] at md
  have next : closingState c s (project c.a (view d.mem)) := by
    rw [closingState,if_pos data,md]
    exact ⟨_,prev,rfl⟩
  by_cases zero : amount c.a.q = 0
  · obtain ⟨f,rf,hf,mf,f0,f3,f4⟩ := hasDataNo e hd d6 zero
    obtain ⟨g,rg,hg,mg,g0,g3,g4⟩ := afterDataYes e hf
    rw [mf] at mg
    rw [← mg] at next
    obtain ⟨u,ru,hu,post⟩ := endRoute e env ⟨ok,.inr ⟨le,zero⟩⟩ hg next
      (g0.trans (f0.trans d0)) (g4.trans (f4.trans d4)) (g3.trans (f3.trans d3))
      (by erw [mg,md,savedField e _ _ 1472 88 (by decide) ⟨88,by decide,by decide,by decide,rfl⟩,slot]) (by erw [mg,md,savedField e _ _ 1472 48 (by decide) ⟨48,by decide,by decide,by decide,rfl⟩,off])
    rw [closingState,if_pos data] at post
    simp only [dataPath,if_neg bad,if_pos zero]
    exact ⟨u,(Runs.code (ra.append rb)).join ((Runs.code (rd.append rf)).join ((Runs.code rg).join ru)),hu,post⟩
  · obtain ⟨u,ru,hu,mu⟩ := hasDataYes e hd d6 zero
    rw [closingState,if_pos data,← mu] at next
    simp only [dataPath,if_neg bad,if_neg zero,List.append_nil]
    exact ⟨u,(Runs.code (ra.append rb)).join (Runs.code (rd.append ru)),hu,next⟩

end Libp2p.YamuxFrame.X86_64
