import Models.MplexFrameX86_64Route
import Proofs.MplexFrameX86_64Header
import Proofs.MplexFrameX86_64Branch0
import Proofs.MplexFrameX86_64Shield

set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.MplexFrame.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem protectData (e : Boundary rights c s) (h : Untouched c.a m n) {a : Word} (w : c.a.readWord a) :
    n.read64 a = m.read64 a :=
  Unchanged.whole (fun x hx => h x (Args.readable e.geometry w hx))

theorem placeData (e : Boundary rights c s) (m : Arm64.Memory) {a : Word} (w : c.localWord a) (v : Word) :
    Untouched c.a m (m.write64 a v) := by
  intro x hx
  exact Except.store _ _ _ _ (fun hy => e.stackApart x (e.slot _ w x hy) hx)


def Accepted (c : Call) (u : Cpu) :=
  u.regs.rdi = c.a.state ∧ u.regs.rsi = c.a.input ∧
  u.regs.r8 = word (offset c.a.q) ∧ u.regs.r9 = c.a.q.length ∧
  u.regs.r10 = flag c.a.q

theorem validate (e : Boundary rights c s) :
    ∃ u, Segment rights c.base s (validateEvents c) u ∧
      Untouched c.a (view s.mem) (view u.mem) ∧
      (view u.mem).read64 (c.frame+48) = word (offset c.a.q) ∧
      (if malformed c.a.q then At c s u (c.base+942)
       else At c s u (c.base+99) ∧ Accepted c u) := by
  have d := initialData e
  obtain ⟨t,rt,ht,ut,t0,t1,_,_⟩ := enter e
  obtain ⟨a,ra,ha,ma,a0,a1,a4,a5,a6⟩ := getLength e ht t0 t1
    ((protectData e ut .selected).trans d.selected)
    ((protectData e ut .length).trans d.length)
  have ua : Untouched c.a (view s.mem) (view a.mem) := by
    rw [ma]
    exact ut.trans (placeData e _ (⟨48,by decide,by decide,by decide,rfl⟩ : c.localWord (c.frame+48)) _)
  have saved : (view a.mem).read64 (c.frame+48) = word (offset c.a.q) := by rw [ma,savedHere]
  by_cases long : 1048576 < c.a.q.length.toNat
  · obtain ⟨u,ru,hu,mu⟩ := tooLongYes e ha a5 a6 (by simp [BitVec.le_def]; omega)
    refine ⟨u,?_,by rw [mu]; exact ua,by rw [mu]; exact saved,?_⟩
    · simpa only [validateEvents,long,↓reduceIte] using (rt.append ra).append ru
    · simpa [malformed_fields,long] using hu
  obtain ⟨b,rb,hb,mb,b0,b1,b4,b5⟩ := tooLongNo e ha a5 a6 (by simp [BitVec.lt_def]; omega)
  have header : (view b.mem).read64 (c.a.input+8) = c.a.q.header := by
    rw [mb]
    exact (protectData e ua .header).trans d.header
  obtain ⟨p1,r1,h1,m1,v0,v1,v4,v5,v6⟩ := getID e hb
    (b0.trans a0) (b1.trans a1) (b4.trans a4) (b5.trans a5) header
  have prefix1 := ((rt.append ra).append rb).append r1
  by_cases large : c.a.q.header >>> 31 = 0#64
  · obtain ⟨g,rg,hg,mg,g0,g1,g4,g5⟩ := badIDNo e h1 v6 large
    obtain ⟨w,rw1,hw,mw,w0,w1,w4,w5,w6⟩ := getFlag e hg
      (g0.trans v0) (g1.trans v1) (g4.trans v4) (g5.trans v5) (by rw [mg,m1];exact header)
    have prefix2 := (prefix1.append rg).append rw1
    by_cases bad : flag c.a.q = 7#64
    · obtain ⟨u,ru,hu,mu⟩ := reservedYes e hw w6 bad
      refine ⟨u,?_,by rw [mu,mw,mg,m1,mb]; exact ua,by rw [mu,mw,mg,m1,mb]; exact saved,?_⟩
      · simpa [validateEvents,long,large] using prefix2.append ru
      · simpa [malformed_fields,bad] using hu
    obtain ⟨u,ru,hu,mu,u0,u1,u4,u5,u6⟩ := reservedNo e hw w6 bad
    refine ⟨u,?_,by rw [mu,mw,mg,m1,mb]; exact ua,by rw [mu,mw,mg,m1,mb]; exact saved,?_⟩
    · simpa [validateEvents,long,large] using prefix2.append ru
    · have valid : malformed c.a.q = false := by simp [malformed_fields,long,large,bad]
      rw [valid, if_neg (by decide)]
      exact ⟨hu,u0.trans w0,u1.trans w1,u4.trans w4,u5.trans w5,u6.trans w6⟩
  obtain ⟨u,ru,hu,mu⟩ := badIDYes e h1 v6 large
  refine ⟨u,?_,by rw [mu,m1,mb]; exact ua,by rw [mu,m1,mb]; exact saved,?_⟩
  · simpa [validateEvents,long,large] using prefix1.append ru
  · simpa [malformed_fields,large] using hu


end Libp2p.MplexFrame.X86_64
