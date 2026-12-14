import Proofs.MsIsRISCV64Path
import Proofs.MsIsRISCV64Call
import Proofs.MsIsRISCV64Return
import Proofs.MsIsRISCV64Outcome

namespace Libp2p.MsIs.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation)
open VarintLength.RISCV64 (patchWord address_offset region_contains_offset applyPeerWrites)
open ByteComparison.RISCV64 (jobAddress stackRegion linkSlot writeRegions readJob publicTrace)
set_option maxRecDepth 7000
set_option maxHeartbeats 3500000

variable {c : Call} {p : Placement} {s t u : Machine}

def Post (c : Call) (p : Placement) (s u : Machine) : Prop :=
  ABI c p s u ∧ Result c p s u ∧ Frame c p s u

theorem finishPath (e : Entry c p s) (site : AtSite c p s t 20)
    (sp : t.regs.get? .x2 = some c.job) (saved : mappedBytes (p.view t) (c.slot 8) 8 = c.returnPC)
    (output : mappedBytes (p.view t) c.out 8 = result p c s) (fr : Frame c p s t) :
    ∃ u, Path c p (endSites.map Sum.inl) t u ∧ Post c p s u := by
  obtain ⟨a,b,d,u,h20,h21,h22,h23,st,pc,ra,stack,status,mem⟩ := finish e site sp saved
  exact ⟨u,.step h20 (.step h21 (.step h22 (.step h23 (.done pc)))),
    ⟨st,pc,ra,stack,status⟩,⟨status,(word_mem (p:=p) (s:=u) (t:=t) (a:=c.out) mem).trans output⟩,
    fr.mem mem⟩

theorem comparePath (e : Entry c p s) (small : c.count.toNat ≤ maximumComparedBytes)
    (st : Stable p s t) (loaded : Loaded c p t) (mem : t.mem = (prepared c p s).mem)
    (pc : t.regs.get? .PC = some (callee c.base)) (link : t.regs.get? .x1 = some (resume c.base))
    (sp : t.regs.get? .x2 = some c.job) (job : t.regs.get? .x10 = some c.job)
    (left : t.regs.get? .x11 = some c.left) (right : t.regs.get? .x12 = some c.right)
    (out : t.regs.get? .x13 = some c.out) :
    ∃ u, Path c p ((childTrace c).map Sum.inr ++ endSites.map Sum.inl) t u ∧ Post c p s u := by
  have data : readJob p t c.job = compareDescriptor c := by
    exact descriptorAtCall e (t:=t) (initial:=cleared c p s) mem
  have pre := compareEntry e small st loaded data pc link sp job left right out
  obtain ⟨v,run,abi,fr,post,_,bounds⟩ := ByteComparison.RISCV64.certifiedInvocation pre
  rw [data] at run bounds
  have at20 : AtSite c p s v 20 :=
    ⟨comparatorStable st abi.2.2.2,childLoaded e loaded fr,abi.1⟩
  obtain ⟨u,rest,h⟩ := finishPath e at20 abi.2.2.1 (childLink e mem fr)
    (childResult e small st data mem post) (Frame.nested e ((preparedFrame e).mem mem) fr)
  exact ⟨u,.nested run bounds rest,h⟩

theorem normalPath (e : Entry c p s) (small : c.count.toNat ≤ maximumComparedBytes)
    (here : AtSite c p s t 6) (sp : t.regs.get? .x2 = some c.job)
    (count : t.regs.get? .x5 = some c.count) (record : t.regs.get? .x10 = some c.record)
    (right : t.regs.get? .x11 = some c.right) (out : t.regs.get? .x13 = some c.out)
    (mem : t.mem = (cleared c p s).mem) :
    ∃ u, Path c p (bodySites.map Sum.inl ++ ((childTrace c).map Sum.inr ++ endSites.map Sum.inl)) t u ∧
      Post c p s u := by
  obtain ⟨a,b,d,f,h6,h7,h8,h9,site,hd,sub,limit,regs,m⟩ := loadHeaders e here record mem
  have keep (r : Register) (a : r ≠ .PC) (b : r ≠ .nextPC)
      (x : r ≠ .x6) (y : r ≠ .x7) (z : r ≠ .x28) := regs r a b x y z
  have fps := (keep .x2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans sp
  have fct := (keep .x5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans count
  obtain ⟨g,h,i,j,k,l,h10,h11,h12,h13,h14,h15,after,kept,stored⟩ :=
    writeDescriptor e site fps hd fct sub limit
  obtain ⟨q,r,v,w,h16,h17,h18,h19,st,loaded,pc,link,ptr,job,lhs,rhs,dst,finalMem⟩ :=
    setArguments e after ((kept .x2 (by decide) (by decide)).trans fps)
      ((kept .x11 (by decide) (by decide)).trans
        ((keep .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans right))
      ((kept .x10 (by decide) (by decide)).trans
        ((keep .x10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans record))
      ((kept .x13 (by decide) (by decide)).trans
        ((keep .x13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans out))
  have ready : w.mem = (prepared c p s).mem :=
    finalMem.trans (stored.trans (patchWords_mem p _ (s:=f) (t:=cleared c p s) (m.trans mem)))
  obtain ⟨u,rest,ok⟩ := comparePath e small st loaded ready pc link ptr job lhs rhs dst
  refine ⟨u,?_,ok⟩
  exact .step h6 (.step h7 (.step h8 (.step h9 (.step h10 (.step h11 (.step h12 (.step h13 (.step h14 (.step h15 (.step h16 (.step h17 (.step h18 (.step h19 (rest))))))))))))))

theorem serial (e : Entry c p s) : ∃ u, Path c p (trace c) s u ∧ Post c p s u := by
  obtain ⟨a,b,d,f,g,h0,h1,h2,h3,h4,site,sp,count,limit,record,right,out,mem⟩ := entryPrefix e
  obtain ⟨h5,next⟩ := branch e site count limit
  have register (r : Register) (x : r ≠ .PC) (y : r ≠ .nextPC) :=
    branch_register (c:=c) (t:=g) (r:=r) x y
  have memory : (afterBranch c g).mem = (cleared c p s).mem := (branch_memory _ _).trans mem
  have stack := (register .x2 (by decide) (by decide)).trans sp
  by_cases small : c.count.toNat ≤ maximumComparedBytes
  · have here : AtSite c p s (afterBranch c g) 6 := by
      unfold maximumComparedBytes at small
      simpa only [branchTarget,if_neg (Nat.not_lt_of_ge small)] using next
    obtain ⟨u,rest,ok⟩ := normalPath e small here stack
      ((register .x5 (by decide) (by decide)).trans count)
      ((register .x10 (by decide) (by decide)).trans record)
      ((register .x11 (by decide) (by decide)).trans right)
      ((register .x13 (by decide) (by decide)).trans out) memory
    refine ⟨u,?_,ok⟩
    rw [trace,if_pos small,List.append_assoc,List.append_assoc]
    exact .step h0 (.step h1 (.step h2 (.step h3 (.step h4 (.step h5 rest)))))
  · have here : AtSite c p s (afterBranch c g) 20 := by
      unfold maximumComparedBytes at small
      simpa only [branchTarget,if_pos (Nat.lt_of_not_ge small)] using next
    have zero : result p c s = 0 := by simp [result,isMatch,small]
    have written := (word_mem (p:=p) (s:=afterBranch c g) (t:=cleared c p s) (a:=c.out) memory).trans (clearWord e)
    have saved := (word_mem (p:=p) (s:=afterBranch c g) (t:=cleared c p s) (a:=c.slot 8) memory).trans (initialWrite e)
    obtain ⟨u,rest,ok⟩ := finishPath e here stack saved (written.trans zero.symm) ((clearFrame e).mem memory)
    refine ⟨u,?_,ok⟩
    rw [trace,if_neg small,List.append_nil]
    exact .step h0 (.step h1 (.step h2 (.step h3 (.step h4 (.step h5 rest)))))

end Libp2p.MsIs.RISCV64
