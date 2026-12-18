import Proofs.QOpenedRISCV64BindCall
import Proofs.QOpenedRISCV64RejectCall
import Proofs.QOpenedRISCV64CancelCall
import Proofs.QOpenedRISCV64PathUnwanted
import Proofs.QOpenedRISCV64PathBind
import Proofs.QOpenedRISCV64PathReject
import Proofs.QOpenedRISCV64PathRejected
import Proofs.QOpenedRISCV64PathCancel
import Proofs.QOpenedRISCV64PathCancelled
import Proofs.QOpenedRISCV64Finish
noncomputable section
namespace Libp2p.QOpened.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

open SeenFind (AtByte)


def Done (c : Call) (p : Mapping) (s t : Machine) :=
  Stable p s t ∧ t.regs.get? .PC = some c.caller ∧ t.regs.get? .x2 = some c.stack ∧
  t.regs.get? .x1 = some c.caller ∧ t.regs.get? .x10 = some 0#64 ∧
  Matches c p s t ∧ Delta p c.owned s t

variable {h : Machine}


def Completes (c : Call) (p : Mapping) (s t : Machine) (ks : List Block) :=
  ∃ v, Chain c p t v ks ∧ Done c p s v

theorem prepend {k : Block} {ks : List Block} (step : Piece c p t u k)
    (rest : Completes c p s u ks) : Completes c p s t (k::ks) := by
  obtain ⟨v,path,ok⟩ := rest
  exact ⟨v,⟨u,step,path⟩,ok⟩

theorem code {k : List Observation} {ks : List Block} (step : Segment c.base c.caller t k u)
    (rest : Completes c p s u ks) : Completes c p s t (.code k::ks) :=
  prepend (k:=.code k) step rest

theorem done (e : Boundary c p s) (f : Searched c p s h) (l : Live c p s t 76)
    (sp : t.regs.get? .x2 = some c.frame) (d : Delta p c.rest (spills c p s) t)
    (mem : t.mem = (result c p h).mem) : Completes c p s t (finishRoute c) := by
  obtain ⟨v,path,stable,pc,stack,link,status,m,delta⟩ := finish e l sp d
  exact ⟨v,⟨v,path,rfl⟩,stable,pc,stack,link,status,⟨h,f,m.trans mem⟩,delta⟩

theorem doBind (e : Boundary c p s) (f : Searched c p s h) (ok : binds c.q)
    (l : Live c p s t 73) (sp : t.regs.get? .x2 = some c.frame)
    (mem : t.mem = (pending c p h).mem) (d : Delta p c.rest (spills c p s) t) :
    Completes c p s t (bindRoute c) := by
  obtain ⟨x,path,pre,args⟩ := stepBind e l mem d sp
  obtain ⟨y,part,live,stk,eq,delta⟩ := bindCall e ok f (d.same mem.symm) pre args
  apply code path
  apply prepend part
  apply done e f live stk delta
  rw [eq]
  rcases ok with b|⟨a,g⟩
  · simp only [result,reference,pending,b,reduceCtorEq,↓reduceIte]; rfl
  · simp only [result,reference,pending,a,↓reduceIte,if_neg g]; rfl

theorem doCancel (e : Boundary c p s) (f : Searched c p s h) (ok : decision c.q = .abort)
    (l : Live c p s t 37) (sp : t.regs.get? .x2 = some c.frame)
    (mem : t.mem = h.mem) (ptr : t.regs.get? .x10 = some c.state) :
    Completes c p s t [.code (cancelPath c),.cancel,.code (cancelledPath c),.code (finishPath c)] := by
  obtain ⟨x,path,pre,args⟩ := stepCancel e l mem ((lookupRest e f).same mem) sp ptr
  obtain ⟨y,part,live,stk,eq,delta⟩ := cancelCall e ok f pre args
  obtain ⟨w,jump,last,m,sp'⟩ := stepCancelled e live (m:=y) rfl stk
  apply code path
  apply prepend part
  apply code jump
  apply done e f last sp' (delta.same m)
  rw [m,eq,result,reference,ok]
  rfl

theorem doReject (e : Boundary c p s) (f : Searched c p s h) (ok : rejects c.q)
    (l : Live c p s t 67) (sp : t.regs.get? .x2 = some c.frame)
    (mem : t.mem = (pending c p h).mem) (later : Delta p c.later (saved c p s) (pending c p h)) :
    Completes c p s t (rejectRoute c) := by
  have d := (savedRest e).chain later (fun _ hx => laterRest hx)
  have ev := (laterState e later 1504 (Nat.le_trans (by decide) (stateFit e.valid))).trans e.inputs.events
  obtain ⟨x,path,pre,args⟩ := stepReject e ev l mem (d.same mem) sp
  obtain ⟨y,part,live,stk,eq,delta⟩ := rejectCall e ok f d pre args
  obtain ⟨w,jump,last,m,sp'⟩ := stepRejected e live (m:=y) rfl stk
  apply code path
  apply prepend part
  apply code jump
  apply done e f last sp' (delta.same m)
  rw [m,eq]
  rcases ok with b|⟨a,g⟩
  · simp only [result,reference,pending,b,reduceCtorEq,↓reduceIte]; rfl
  · simp only [result,reference,pending,a,↓reduceIte,if_pos g]; rfl

theorem doUnwanted (e : Boundary c p s) (f : Searched c p s h)
    (why : decision c.q = unwanted c.q ∨ (decision c.q = .create ∧ allocated c.q = 0))
    (l : Live c p s t 65) (sp : t.regs.get? .x2 = some c.frame)
    (mem : t.mem = (pending c p h).mem) (later : Delta p c.later (saved c p s) (pending c p h)) :
    Completes c p s t (unwantedRoute c) := by
  obtain ⟨x,path,live,m,stk,_⟩ := stepUnwanted e (laterWire e later) l mem sp
  unfold unwantedRoute
  apply code path
  by_cases zero : c.q.wire = 0
  · rw [if_pos zero]
    rw [if_pos (show c.q.wire = 0#64 from zero)] at live
    apply done e f live stk (((savedRest e).chain later (fun _ hx => laterRest hx)).same m)
    rcases why with a|a
    · rw [unwanted,if_pos zero] at a
      rw [m,result,reference,pending,a]
      rfl
    · exact False.elim (wireNeeded c.q (.inr (.inr a)) zero)
  rw [if_neg zero]
  rw [if_neg (show c.q.wire ≠ 0#64 from zero)] at live
  apply doReject e f _ live stk m later
  simpa only [rejects,unwanted,if_neg zero] using why

theorem unwantedEarly (e : Boundary c p s) (f : Searched c p s h)
    (why : decision c.q = unwanted c.q) (l : Live c p s t 65)
    (sp : t.regs.get? .x2 = some c.frame) (mem : t.mem = h.mem) :
    Completes c p s t (unwantedRoute c) := by
  have a : pending c p h = h := by rw [pending,why,unwanted]; split <;> rfl
  apply doUnwanted e f (.inl why) l sp <;> rw [a]
  · exact mem
  · exact lookupChanges e f

end Libp2p.QOpened.RISCV64
