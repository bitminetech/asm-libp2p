import Proofs.ShellCloseX86_64WindowsCommon
namespace Libp2p.ShellClose.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


theorem returnFromCleanup {post : Post}
    (pick : ∀ b s t r q rc n, verified b s t r q rc n → post b s t r q rc n)
    (e : Boundary r b s)
    {x y : Cpu} {refs more n : Nat} {rc : Option (BitVec 32)}
    (call : CleanupCall b s m x)
    (g : Good s (finalMemory s) x.mem)
    (abi : ShellWsaEnd.X86_64.Preserved x y)
    (change : Stable (ShellWsaEnd.X86_64.owned x) x.mem y.mem)
    (flag : y.mem.readSize .q (ShellWsaEnd.X86_64.field x) = (cleanup (started s) refs rc).started)
    (count : more = (cleanup (started s) refs rc).references)
    (bound : n ≤ 17) : Finish post r b s y refs more rc n := by
  have full := thenWrite g.stable (widen change (fun _ hit => within e.header call hit))
  have stk := call.2.2.1
  have ctx := call.2.2.2.2.1
  obtain ⟨kept,back,sp,live⟩ := abi
  have state : StateAt b s 162 y.mem y := by
    refine ⟨?_,live,?_,combine call.2.2.2.1 kept,rfl⟩
    · rw [back,ShellWsaEnd.X86_64.ret,stk,call.2.2.2.2.2,readStored]
      rfl
    · simp [sp,stk,link,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rw [ShellWsaEnd.X86_64.field,ctx] at flag
  refine conclude pick e state full ?_ flag count bound
  intro p noStack noFlag
  have away : ¬ShellWsaEnd.X86_64.owned x p := by
    rintro (tmp|f)
    · exact noStack (.inr (internal stk tmp))
    · rw [ShellWsaEnd.X86_64.field,ctx] at f
      exact noFlag f
  exact (change p away).trans (g.same p noStack)

theorem shutdown {post : Post}
    (pick : ∀ b s t r q rc n, verified b s t r q rc n → post b s t r q rc n)
    (e : Boundary r b s) (os : Platform r b s) {refs : Nat} (owns : started s = 1 → 0 < refs)
    (g : Good s (finalMemory s) m) (flag : m.readSize .q (context s+72) = started s)
    (state : StateAt b s 157 m v) (ctx : v.regs.rdi = context s) :
    Shutdown post r b s v refs := by
  obtain ⟨x,invoke,call⟩ := invoke e g state ctx
  obtain ⟨entry,same,initial⟩ := cleanupOK e os call g flag
  refine ⟨x,invoke,entry,call.2.2.1,call.2.2.2.2.1,initial,?_⟩
  split
  · rename_i inactive
    obtain ⟨y,seg,abi,_,mem⟩ := ShellWsaEnd.X86_64.skip entry (initial.trans inactive)
    have change : Stable (ShellWsaEnd.X86_64.owned x) x.mem y.mem := by
      rw [mem]
      exact fun _ _ => rfl
    have unchangedFlag : y.mem.readSize .q (ShellWsaEnd.X86_64.field x) = started s := by
      rw [mem]
      exact initial
    refine ⟨y,seg,fun _ other => ShellWsaEnd.X86_64.segment_unique other seg rfl,?_⟩
    exact returnFromCleanup pick e call same abi change unchangedFlag rfl
      (by simp [ShellWsaEnd.X86_64.skipped,ShellWsaEnd.X86_64.prefixTrace,ShellWsaEnd.X86_64.exitTrace])
  · rename_i live
    have active := e.flag.resolve_left live
    have one := initial.trans active
    obtain ⟨u,before,ready,sent⟩ := ShellWsaEnd.X86_64.send entry one
    refine ⟨u,before,ready,owns active,fun _ other => ShellWsaEnd.X86_64.segment_unique other before rfl,?_⟩
    intro q rc more reply
    obtain ⟨y,tail,abi,⟨_,value,refsEq⟩,foot,bound⟩ := ShellWsaEnd.X86_64.complete entry one sent reply
    have change : Stable (ShellWsaEnd.X86_64.owned x) x.mem y.mem := by
      exact fun p h => foot p (fun tmp => h (.inl tmp)) (.inr fun hit => h (.inr hit))
    refine ⟨y,tail,bound,?_⟩
    exact returnFromCleanup pick e call same abi change value refsEq
      (Nat.add_le_add_left (Nat.le_trans bound.1 (by decide : 12 ≤ 16)) 1)

end Libp2p.ShellClose.X86_64.Windows
