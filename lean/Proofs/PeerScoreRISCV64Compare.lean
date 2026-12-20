import Proofs.PeerScoreRISCV64Flow
import Proofs.PeerScoreRISCV64Operands
noncomputable section
namespace Libp2p.PeerScore.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Binary64 (File)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
variable {c : Call} {p : Mapping} {s t u : Machine} {f : File}


structure Changed (t u : Machine) (reg : Register) : Prop where
  mem : u.mem = t.mem
  gpr : ∀ r, integer r → r ≠ reg → u.regs.get? r = t.regs.get? r

theorem Changed.later {r : Register} (h : Changed t u r) {v : Machine} (k : Preserves u v) :
    Changed t v r := ⟨k.mem.trans h.mem,fun a g d => (k.gpr a g).trans (h.gpr a g d)⟩

theorem Preserves.thenChange {r : Register} (h : Preserves t u) {v : Machine} (k : Changed u v r) :
    Changed t v r := ⟨k.mem.trans h.mem,fun a g d => (k.gpr a g d).trans (h.gpr a g)⟩

theorem Live.compare {i j : Fin 166} (l : Live c p s t i) (e : Boundary c p s)
    (f : File) (a b : BitVec 5) (eq : Bool) (dst : regidx) (reg : Register)
    (castWord : Word → RegisterType reg)
    (shape : executeScalar (siteAt i).scalar f =
      Binary64.compareD f (.Fregidx b) (.Fregidx a) dst eq)
    (write : ∀ m w, (wX_bits dst w).run m = .ok () (put m reg (castWord w)))
    (changed : volatile reg = true) (other : .nextPC ≠ reg) (notPC : reg ≠ .PC)
    (ev : observe c.base (siteAt i) t = event c.base i none)
    (seq : sequentialTarget 0 i = sitePC 0 j) :
    ∃ u, Segment c.base c.caller t f [event c.base i] u f ∧ Live c p s u j ∧
      Changed t u reg ∧ u.regs.get? reg = some (castWord (cmpWord eq (f a) (f b))) := by
  obtain ⟨ctl,status,sc,mode,ms⟩ := resultCSR e l.stable
  have cf : (prepared c.base i t).regs.get? .fcsr = some ctl := (prepare_read (by decide)).trans sc
  have st : (prepared c.base i t).regs.get? .mstatus = some status := (prepare_read (by decide)).trans ms
  let prep := prepared c.base i t
  let flagged := accrue prep ctl status (cmpFlags eq (f a) (f b))
  let state := put flagged reg (castWord (cmpWord eq (f a) (f b)))
  have ex : (executeScalar (siteAt i).scalar f).run prep = .ok (RETIRE_SUCCESS,f) state :=
    (congrArg (fun op : SailM Binary64.Result => op.run prep) shape).trans
      (compare_run f prep ctl status cf st a b eq dst reg castWord write)
  have next : state.regs.get? .nextPC = some (sequentialTarget c.base i) := by
    unfold state flagged
    rw [getOther _ _ _ _ other,accrueOther _ _ _ _ (by decide) (by decide)]
    exact read_put _ _ _
  have stable := ((l.stable.put .nextPC _ rfl).flags cf st (cmpFlags eq (f a) (f b))).put reg
    (castWord (cmpWord eq (f a) (f b))) changed
  have memory : state.mem = t.mem := by
    change flagged.mem = t.mem
    unfold flagged accrue
    split <;> rfl
  obtain ⟨edge,live⟩ := l.sequential e ex next stable memory seq
  refine ⟨_,?_,live,⟨memory,?_⟩,?_⟩
  · rw [← ev]
    exact edge (.done _ _)
  · rintro r ⟨pc,n,m,fc,_⟩ d
    unfold state flagged
    rw [getOther _ _ _ _ pc,getOther _ _ _ _ d,accrueOther _ _ _ _ m fc]
    exact prepare_read n
  · rw [getOther _ _ _ _ notPC]
    exact read_put _ _ _

def boolWord (x : Bool) : Word := if x then 1 else 0

theorem cmpWordEq (a b : Word) :
    cmpWord true a b = boolWord (Binary64.eqValue a b) := by
  unfold cmpWord
  simp only [if_true]
  cases Binary64.eqValue a b <;> rfl

theorem cmpWordLt (a b : Word) :
    cmpWord false a b = boolWord (PeerScore.Binary64.less .riscv64 a b) := by
  change zero_extend (m := 64) (bool_to_bit (ScoreMeshLeave.Binary64.rvLess a b)) =
    boolWord (ScoreMeshLeave.Binary64.rvLess a b)
  cases ScoreMeshLeave.Binary64.rvLess a b <;> rfl

end Libp2p.PeerScore.RISCV64
