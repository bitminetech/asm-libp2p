import Proofs.ShellCloseARM64WindowsCommon
namespace Libp2p.ShellClose.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


theorem returnFromCleanup {post : Post}
    (pick : ∀ b s t r q rc n, verified b s t r q rc n → post b s t r q rc n)
    (e : Boundary b s) (os : Platform b s)
    {x y : State} {refs more n : Nat} {rc : Option (BitVec 32)}
    (call : CleanupCall b s m x)
    (g : Good s (finalMemory s) x.mem)
    (abi : ShellWsaEnd.ARM64.Preserved x y)
    (change : Stable (ShellWsaEnd.ARM64.owned x) x.mem y.mem)
    (flag : y.mem.read64 (ShellWsaEnd.ARM64.field x) = (cleanup (started s) refs rc).started)
    (count : more = (cleanup (started s) refs rc).references)
    (bound : n ≤ 17) : Finish post b s y refs more rc n := by
  have full := thenWrite g.stable (widen change (fun _ hit => within e.header call hit))
  have stk := call.2.2.1
  have ctx := call.2.2.2.2.1
  obtain ⟨kept,back,sp,live⟩ := abi
  have state : StateAt b s 152 y.mem y := by
    exact ⟨back.trans call.2.2.2.2.2.1,live,sp.trans stk,combine call.2.2.2.1 kept,rfl⟩
  have restore : Restorable s y.mem := by
    have away (p : Word) (h : body s p) : ¬ShellWsaEnd.ARM64.owned x p := by
      rintro (tmp|field)
      · exact os.independent _ (internal stk tmp) h
      · rw [ShellWsaEnd.ARM64.field,ctx] at field
        have cap := e.header
        exact e.stackFree p (.inl h) (slice (k:=72) (by omega) field)
    have rd (j : Nat) (hj : j+8 ≤ 48) :
        y.mem.read64 (frame s+word j) = x.mem.read64 (frame s+word j) :=
      fixed change (fun p h => away p (slice hj h))
    have f := rd 0 (by decide)
    have l := rd 8 (by decide)
    simp [word] at f l
    simpa [Restorable,f,l] using g.save.2
  rw [ShellWsaEnd.ARM64.field,ctx] at flag
  refine conclude pick e state full restore ?_ flag count bound
  intro p noStack noFlag
  have away : ¬ShellWsaEnd.ARM64.owned x p := by
    rintro (tmp|f)
    · exact noStack (.inr (internal stk tmp))
    · rw [ShellWsaEnd.ARM64.field,ctx] at f
      exact noFlag f
  exact (change.2.2.2 p away).trans (g.same p noStack)

theorem shutdown {post : Post}
    (pick : ∀ b s t r q rc n, verified b s t r q rc n → post b s t r q rc n)
    (e : Boundary b s) (os : Platform b s) {refs : Nat} (owns : started s = 1 → 0 < refs)
    (g : Good s (finalMemory s) m) (flag : m.read64 (context s+72) = started s)
    (state : StateAt b s 148 m v) (ctx : v.readReg64 .x0 = context s) :
    Shutdown post b s v refs := by
  obtain ⟨x,invoke,call⟩ := invoke e g state ctx
  obtain ⟨entry,same,initial⟩ := cleanupOK e os call g flag
  refine ⟨x,invoke,entry,call.2.2.1,call.2.2.2.2.1,initial,?_⟩
  split
  · rename_i inactive
    obtain ⟨y,seg,abi,_,mem⟩ := ShellWsaEnd.ARM64.skip entry (initial.trans inactive)
    have change : Stable (ShellWsaEnd.ARM64.owned x) x.mem y.mem := by
      rw [mem]
      exact widen (ShellWsaEnd.ARM64.saveOK x) (fun _ hit => Or.inl hit)
    have unchangedFlag : y.mem.read64 (ShellWsaEnd.ARM64.field x) = started s := by
      rw [mem]
      exact (ShellWsaEnd.ARM64.getField entry).trans initial
    refine ⟨y,seg,fun _ other => ShellWsaEnd.ARM64.segment_unique other seg rfl,?_⟩
    exact returnFromCleanup pick e os call same abi change unchangedFlag rfl
      (by simp [ShellWsaEnd.ARM64.skipped,ShellWsaEnd.ARM64.prefixTrace,ShellWsaEnd.ARM64.exitTrace])
  · rename_i live
    have active := e.flag.resolve_left live
    have one := initial.trans active
    obtain ⟨u,before,ready,sent⟩ := ShellWsaEnd.ARM64.send entry one
    refine ⟨u,before,ready,owns active,fun _ other => ShellWsaEnd.ARM64.segment_unique other before rfl,?_⟩
    intro q rc more reply
    obtain ⟨y,tail,abi,⟨_,value,refsEq⟩,foot,bound⟩ := ShellWsaEnd.ARM64.complete entry one sent reply
    have change : Stable (ShellWsaEnd.ARM64.owned x) x.mem y.mem := by
      obtain ⟨z,run,_,_,mem⟩ := ShellWsaEnd.ARM64.receive entry sent reply
      have eq : z = y := bound.2 z run
      rw [← eq,mem]
      exact ShellWsaEnd.ARM64.finalFrame sent reply
    refine ⟨y,tail,bound,?_⟩
    exact returnFromCleanup pick e os call same abi change value refsEq
      (Nat.add_le_add_left (Nat.le_trans bound.1 (by decide : 16 ≤ 16)) 1)

end Libp2p.ShellClose.ARM64.Windows
