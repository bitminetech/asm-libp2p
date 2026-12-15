import Proofs.SeenDropTailRISCV64Branch
import Proofs.IdxDelRISCV64Equal
import Proofs.SeenDropTailTransport
noncomputable section
namespace Libp2p.SeenDropTail.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



theorem branch1 (e : Boundary c p s) (l : Live c p s t 1) {x : Address}
    (left : t.regs.get? .x5 = some x) :
    let m := prepared c.base 1 t
    (executeScalar (siteAt 1).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ 0 then put m .nextPC (sitePC c.base 4) else m) := by
  let m := prepared c.base 1 t
  have cur : m.regs.get? .PC = some (sitePC c.base 1) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 1 + sign_extend (m := 64) (12#13) = sitePC c.base 4 := by
    change c.base + 4#64 + (12#64) = c.base + 16#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 4) 0 = 0#1 := VarintLength.RISCV64.aligned_offset _ e.even 16 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg5 m _ ((prepare_read (by decide)).trans left)
  have ex := IdxFind.RISCV64.branch m (.Regidx 5) (.Regidx 0) false x 0 _ _ (12#13)
    cur lhs rfl dest aligned (e.profile _ prep).1
  by_cases test : x = 0 <;> simpa [test] using ex

def Final (c : Call) (p : Mapping) (s t : Machine) (v : Word) (m : Machine) :=
  Stable p s t ∧ t.regs.get? .PC = some c.caller ∧ t.regs.get? .x10 = some v ∧ t.mem = m.mem

theorem success (e : Boundary c p s) {m : Machine} (l : Live c p s t 2) (mem : t.mem = m.mem) :
    ∃ u, Segment c.base c.caller t [event c.base 2,event c.base 3] u ∧ Final c p s u 0 m := by
  let x := advanceRegister c.base 2 t .x10 0#64
  have ex := Observed.RISCV64.execute_addi (prepared c.base 2 t) _ (.Regidx 0) (.Regidx 10) 0 0 rfl (put10 _ _)
  obtain ⟨h,lx⟩ := l.writeReg (j:=3) e .x10 0#64 rfl (by decide) rfl ex
  have edge : Recorded c (event c.base 2) t x := h.recorded rfl
  have link : x.regs.get? .x1 = some c.caller := (lx.stable.registers .x1 rfl).trans e.returnPtr
  have prep : Stable p s (prepared c.base 3 x) := lx.stable.put .nextPC _ rfl
  have ret := execute_saved_return (prepared c.base 3 x) c.caller (sequentialTarget c.base 3)
    (by rw [prepare_read (by decide)]; exact link) (read_put _ _ _) e.returnEven
    (e.profile _ prep).1 (e.profile _ prep).2
  have last : Recorded c (event c.base 3) x (returns 3 c.base c.caller x) :=
    Edge.recorded (lx.step e ret (read_put _ _ _)) rfl
  refine ⟨_,edge (last (.done _)),(prep.put .nextPC _ rfl).put .PC _ rfl,read_put _ _ _,?_,mem⟩
  rw [returns,read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),prepare_read (by decide)]
  exact advance_known _ _ _ _ _ (by decide)



def Ready (c : Call) (p : Mapping) (s t : Machine) :=
  Stable p s t ∧ t.regs.get? .PC = some (c.base+24) ∧
  t.regs.get? .x10 = s.regs.get? .x10 ∧ t.regs.get? .x11 = s.regs.get? .x11 ∧
  t.regs.get? .x12 = s.regs.get? .x12 ∧
  t.mem = (storeWord p s c.count (word (c.q.used-1))).mem

theorem start (e : Boundary c p s) :
    ∃ t, Segment c.base c.caller s (prologue c) t ∧
      (if c.q.used = 0 then Final c p s t 0 s else Ready c p s t) := by
  have l0 : Live c p s s 0 := ⟨IdxDel.RISCV64.Stable.refl _ _,e.image,by simpa [sitePC,siteAt,sites] using e.pc⟩
  let a := advanceRegister c.base 0 s .x5 (word c.q.used)
  obtain ⟨h0,l1⟩ := l0.load (j:=1) (ptr:=c.count) (a:=c.count) (word:=word c.q.used) e
    (.Regidx 13) (.Regidx 5) 0 .x5 id rfl ⟨rfl,rfl⟩ e.aligned (BitVec.add_zero _)
    (reg13 _ _ ((prepare_read (by decide)).trans e.countPointer)) e.counter put5 rfl (by decide) rfl
  have edge0 : Recorded c (event c.base 0 (some (c.count,8))) s a := by
    apply h0.recorded
    change event c.base 0 ((s.regs.get? .x13).map (fun x => (x + (0#64),8))) = _
    rw [e.countPointer]; simp only [Option.map_some,BitVec.add_zero]
  have val : a.regs.get? .x5 = some (word c.q.used) := advance_known _ _ _ _ _ (by decide)
  have test := branch1 e l1 val
  dsimp only at test
  by_cases emp : c.q.used = 0
  · rw [if_neg (show ¬word c.q.used ≠ 0 from by simp [emp,word])] at test
    obtain ⟨edge1,l2⟩ := l1.fall (j:=2) e rfl test
    obtain ⟨t,tail,ok⟩ := success (m:=s) e l2 rfl
    refine ⟨t,?_,by rw [if_pos emp]; exact ok⟩
    rw [prologue,if_pos emp]
    exact edge0 (edge1.recorded (data:=none) rfl tail)
  obtain ⟨nz,dec⟩ := countFacts e.valid emp
  rw [if_pos nz] at test
  let d := redirect c.base 1 4 a
  obtain ⟨edge1,l4⟩ := l1.taken (j:=4) e test
  let w := word (c.q.used-1)
  let f := advanceRegister c.base 4 d .x5 w
  have old : d.regs.get? .x5 = some (word c.q.used) :=
    (redirected _ _ _ _ _ (by decide) (by decide)).trans val
  have sub := Observed.RISCV64.execute_addi (prepared c.base 4 d) _ (.Regidx 5) (.Regidx 5)
    (-1#12) (word c.q.used) (reg5 _ _ ((prepare_read (by decide)).trans old)) (put5 _ _)
  have diff : word c.q.used + sign_extend (m := 64) (-1#12) = w := by
    rw [← show word (c.q.used-1) = w from rfl,← dec,BitVec.sub_eq_add_neg]
    rfl
  rw [diff] at sub
  obtain ⟨edge4,l5⟩ := l4.writeReg (j:=5) e .x5 w rfl (by decide) rfl sub
  have arg : f.regs.get? .x13 = some c.count := by
    simp (disch := decide) only [f,d,a,advance_other,redirected,e.countPointer]
  have num : f.regs.get? .x5 = some w := advance_known _ _ _ _ _ (by decide)
  obtain ⟨edge5,st⟩ := l5.store (ptr:=c.count) (a:=c.count) (word:=w) e
    (.Regidx 5) (.Regidx 13) 0 rfl rfl e.aligned (BitVec.add_zero _)
    (reg13 _ _ ((prepare_read (by decide)).trans arg)) (reg5 _ _ ((prepare_read (by decide)).trans num))
  have last : Recorded c (event c.base 5 (some (c.count,8))) f (storeAdvanced p c.base 5 f c.count w) := by
    apply edge5.recorded
    change event c.base 5 ((f.regs.get? .x13).map (fun x => (x + (0#64),8))) = _
    rw [arg]; simp only [Option.map_some,BitVec.add_zero]
  refine ⟨storeAdvanced p c.base 5 f c.count w,?_,?_⟩
  · rw [prologue,if_neg emp]
    exact edge0 (edge1.recorded (data:=none) rfl (edge4.recorded (data:=none) rfl (last (.done _))))
  · rw [if_neg emp]
    refine ⟨st,?_,?_,?_,?_,rfl⟩
    · refine (read_put _ _ _).trans ?_
      change some (c.base + 20#64 + 4#64) = _
      rw [BitVec.add_assoc]; rfl
    all_goals simp (disch := decide) only [f,d,a,advance_other,redirected,store_other]

end Libp2p.SeenDropTail.RISCV64
