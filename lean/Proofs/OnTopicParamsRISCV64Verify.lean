import Proofs.OnTopicParamsRISCV64Mark
import Proofs.OnTopicParamsRISCV64More
import Proofs.OnTopicParamsRISCV64Last
import Proofs.OnTopicParamsRISCV64Advance
import Proofs.OnTopicParamsRISCV64Vacant
import Proofs.OnTopicParamsRISCV64Empty
import Proofs.OnTopicParamsRISCV64Hit
import Proofs.OnTopicParamsRISCV64Restart
import Proofs.OnTopicParamsRISCV64Finish
noncomputable section
namespace Libp2p.OnTopicParams.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 7500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



theorem copyAll (e : Boundary c p s) {i j n : Nat} {m : Machine}
    (hi : i < c.q.entries.length) (length : j+n = 55)
    (inv : Copy c p s t i j (if j = 55 then 26 else 20)) (mem : t.mem = m.mem) :
    ∃ u, Segment c.base c.caller t (copies c (c.row i) j n ++ tailTrace c) u ∧
      Output c p s u (word i) ∧ u.mem = (fill c.q (storeWord p) (c.row i+16) j m n).mem := by
  induction n generalizing t m j with
  | zero =>
    rw [if_pos (by omega)] at inv
    obtain ⟨h,l⟩ := inv.live.taken (j:=35) e (jump26 e inv.live)
    let v := redirect c.base 26 35 t
    have edge : Recorded c (event c.base 26) t v := h.recorded rfl
    exact ⟨v,edge (.done _),⟨l,(redirected _ _ _ _ _ (by decide) (by decide)).trans inv.out,
      (redirected _ _ _ _ _ (by decide) (by decide)).trans inv.idx⟩,mem⟩
  | succ n ih =>
    rw [if_neg (by omega)] at inv
    have step : ∃ v, Segment c.base c.caller t (copyTrace c (c.row i) j) v ∧
        Copy c p s v i (j+1) (if j+1 = 55 then 26 else 20) ∧
        v.mem = (storeWord p t (c.row i+16+displacement j) (keyWord c.q j)).mem := by
      split
      · exact last e hi (by omega) (by omega) inv
      · exact more e hi (by omega) (by omega) inv
    obtain ⟨v,path,next,eq⟩ := step
    obtain ⟨u,rest,out,final⟩ := ih (by omega) next (eq.trans (storeEq mem _ _ _))
    rw [copies,fill,List.append_assoc]
    exact ⟨u,path.append rest,out,final⟩

theorem rowNext (c : Call) (i : Nat) : c.row (i+1) = c.row i+456 :=
  TopicFind.record_next _ _ _

theorem allocate (e : Boundary c p s) (test : search c.q = sentinel) {i : Nat} {rows : List Entry}
    (cur : Cursor c p s t i 6) (remain : i + rows.length = c.q.entries.length)
    (data : TopicFind.TableAt (loadWord p s) (p.view s).byteAt (c.row i) rows) :
    ∃ u, Segment c.base c.caller t (walk c (c.row i) rows) u ∧
      Output c p s u (index c.q (free i rows)) ∧
      u.mem = (install (storeWord p) c.state c.q s (free i rows)).mem := by
  induction rows generalizing t i with
  | nil =>
    obtain ⟨u,steps,fr,mem⟩ := empty e cur (by simpa using remain)
    rw [free,walk]
    refine ⟨u,steps,?_,mem⟩
    simpa [index,test] using fr
  | cons row rows ih =>
    have hi : i < c.q.entries.length := by simp at remain; omega
    rw [TopicFind.TableAt] at data
    obtain ⟨_,flag,_,tail⟩ := data
    rw [free,walk]
    cases used : row.used with
    | true =>
      rw [if_pos rfl,if_pos rfl]
      obtain ⟨v,next,start⟩ := advance e cur hi (by simpa [used] using flag)
      obtain ⟨u,steps,fr,mem⟩ := ih start (by simp at remain; omega)
        (by rw [rowNext]; exact tail)
      rw [rowNext] at steps
      exact ⟨u,next.append steps,fr,mem⟩
    | false =>
      rw [if_neg (by decide),if_neg (by decide)]
      obtain ⟨v,next,start⟩ := vacant e cur hi (by simpa [used] using flag)
      obtain ⟨w,marked,pre,mem⟩ := mark e hi start
      obtain ⟨u,steps,fr,final⟩ := copyAll (j := 0) (n := 55) e hi rfl pre mem
      exact ⟨u,next.append (marked.append steps),fr,final⟩

theorem alignedImage : TopicGet.Scan.RISCV64.image.drop 82 = image.take 12 := by decide +kernel

theorem prepare (e : Boundary c p s) (l : Live c p s t 0)
    (d : OnTopicParamsSearch.RISCV64.Found s t c.state c.key c.out c.q.toRequest (search c.q)) :
    ∃ u, Segment c.base c.caller t (startTrace c ++ (if search c.q = sentinel then
      missTrace c ++ walk c (c.row 0) c.q.entries else
      updateTrace c (c.row (search c.q).toNat) ++ (copies c (c.row (search c.q).toNat) 38 17 ++ tailTrace c))) u ∧
      Output c p s u (index c.q (slot c.q)) ∧
      u.mem = (update (storeWord p) c.state c.q s).mem := by
  by_cases test : search c.q = sentinel
  · rw [update,if_pos test,slot,if_pos test,if_pos test]
    obtain ⟨v,first,cur⟩ := restart e l d test
    obtain ⟨u,steps,fr,mem⟩ := allocate (rows := c.q.entries) e test cur (by simp) e.scan.data.2.2.2.2
    rw [← List.append_assoc]
    exact ⟨_,first.append steps,fr,mem⟩
  · rw [update,if_neg test,slot,if_neg test,if_neg test,← List.append_assoc]
    obtain ⟨v,first,pre,mem⟩ := hit e l d test
    obtain ⟨hi,_,_⟩ := d.present test
    obtain ⟨u,steps,fr,final⟩ := copyAll (j := 38) (n := 17) e hi rfl pre mem
    have idx : word (search c.q).toNat = search c.q := by simp [word]
    rw [idx] at fr
    exact ⟨u,first.append steps,fr,final⟩

theorem verified (e : Boundary c p s) :
    ∃ t, Run c p s t ∧ Final c p s t (status c.q) (result c p s) := by
  obtain ⟨m,scan,loc,found⟩ := OnTopicParamsSearch.RISCV64.call e.scan
  have live : Live c p s m 0 := by
    obtain ⟨regs,tags,eff,cyc,choices,ram⟩ := loc.stable
    refine ⟨⟨?_,tags,eff,cyc,choices,ram⟩,?_,?_⟩
    · intro r h
      apply regs
      cases r <;> first | rfl | contradiction
    · intro i hi
      change (m.mem[(p.physical _).toNat]?).getD 0 = _
      rw [found.mem]
      exact e.image i hi
    · rw [loc.pc]
      change some (c.base-82+82#64) = some (c.base+0#64)
      congr 1
      bv_omega
  obtain ⟨u,steps,out,mem⟩ := prepare e live found
  obtain ⟨v,rest,final⟩ := finish e out mem
  exact ⟨v,⟨m,scan,steps.append rest⟩,final⟩

end Libp2p.OnTopicParams.RISCV64
