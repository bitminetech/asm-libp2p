import Models.ShellBindRISCV64Report
import Proofs.ShellBindRISCV64Install
import Proofs.ShellBindRISCV64Failure
import Proofs.ShellBindRISCV64OpenFailed
import Proofs.ShellBindRISCV64Invoke
namespace Libp2p.ShellBind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}


theorem finishStep (b : Boundary p s base state stop) (l : Live p s base t 101)
    (sp : t.regs.get? .x2 = some state.frame) (saved : Saved p state stop t)
    {tr : List Observation} {old : Machine} (seen : Prefix p base stop state v tr t)
    (exactMem : t.mem = old.mem) (same : Same (changes p state) s t) :
    Finished p s base state stop v tr old := by
  obtain ⟨u,run,abi,rc,mem⟩ := succeed b l sp saved seen
  exact ⟨u,run,abi,rc,mem.trans exactMem,same.congr mem⟩

theorem Held.resultWrite (b : Boundary p s base state stop) (h : Held p s state stop t)
    (i : Nat) (hi : i+8 ≤ 48) (align : i%8 = 0) (val : Word) :
    Held p s state stop (store p t (state.result+word i) val) := by
  have st : Same (InRange p state.result 48) t (store p t (state.result+word i) val) :=
    Same.write b (fun _ _ => rfl) (resultSlot b i hi align) ⟨i,hi,rfl⟩
  exact h.after b (fun x free => st x (fun hit => free (.inr hit)))

structure Last (p : Placement) (s : Machine) (state : Args) (stop : Address) (t : Machine) : Prop where
  saved : Saved p state stop t
  memory : Same (changes p state) s t

theorem Last.write (b : Boundary p s base state stop) (h : Last p s state stop t)
    (i : Nat) (hi : i+8 ≤ state.extent) (align : i%8 = 0) (val : Word) :
    Last p s state stop (store p t (state.ctx+word i) val) := by
  have st : Same (Buffer p state) t (store p t (state.ctx+word i) val) :=
    Same.write b (fun _ _ => rfl) (dataSlot b i hi align) ⟨i,hi,rfl⟩
  exact ⟨savedAfter b h.saved st (fun x hit j hj eq => b.stackSeparate x ⟨j,by omega,eq⟩ hit),
    h.memory.trans (fun x free => st x (fun hit => free (.inr (.inr hit))))⟩

theorem commit (b : Boundary p s base state stop) (space : state.request.count < 4)
    (h : Held p s state stop t) (l : Live p s base t 85) (c : Cursor state t)
    {fd : Word} (token : t.regs.get? .x22 = some fd) (src : ShellAddress.NativeValue) :
    Finished p s base state stop t (installTrace base state) (published p state (.bound fd src) t) := by
  obtain ⟨u,path,live,sp,mem⟩ := doInstall b l space c.sp c.ctx c.result token h.count
  have out := h.resultWrite b 8 (by decide) (by decide) (word state.request.count)
  have slot : state.ctx+word (104+8*state.request.count) = state.slot state.request.count := by
    simp [Args.slot,word,BitVec.ofNat_add,BitVec.add_assoc]
  have install := Last.write b ⟨out.saved,out.memory⟩ (104+8*state.request.count)
    (by unfold Args.extent;omega) (by omega) fd
  rw [slot] at install
  have last := install.write b 96 (by unfold Args.extent;decide) (by decide) (word state.request.count+1#64)
  refine finishStep b live sp (last.saved.congr mem) path ?_ (last.memory.congr mem)
  unfold published
  rw [reference,if_neg (Nat.not_le.mpr space)]
  have eq : word (state.request.count+1) = word state.request.count + 1#64 :=
    BitVec.ofNat_add _ _
  simpa only [newCount,eq,store] using mem

variable {fd err : Word} {d : Response} {tr : List Observation} {x : Machine}

theorem failure (b : Boundary p s base state stop) (h : Held p s state stop t)
    (l : Live p s base t 100) (sp : t.regs.get? .x2 = some state.frame)
    (ptr : t.regs.get? .x19 = some state.result) (code : t.regs.get? .x21 = some err)
    (seen : Prefix p base stop state x tr t)
    (out : published p state d t = store p t state.result err) :
    Finished p s base state stop x (tr ++ failureTrace base state) (published p state d t) := by
  obtain ⟨u,path,live,stk,mem⟩ := doFailure b l sp ptr code
  have write := h.resultWrite b 0 (by decide) (by decide) err
  rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at write
  exact finishStep b live stk (write.saved.congr mem) (seen.append path) (by rw [out];exact mem)
    (write.memory.congr mem)

theorem cleanup (b : Boundary p s base state stop) (links : Linked p s base state)
    (a : Active p s base state stop fd 96 t) (code : t.regs.get? .x10 = some err)
    (seen : Prefix p base stop state x tr t) (cause : Word → Response)
    (post : ∀ v, published p state (cause (-err)) v = store p v state.result (-err)) :
    Cleanup p s base state stop fd err cause x tr := by
  apply invokeCloseSocket b links a code seen
  intro rc y _ l h sp ptr val
  exact ⟨h.clean,failure b h.held l sp ptr val (tr:=[]) (fun _ _ g => g) (post y)⟩

end Libp2p.ShellBind.RISCV64
