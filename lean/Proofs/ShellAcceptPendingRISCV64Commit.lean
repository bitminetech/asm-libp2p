import Proofs.ShellAcceptPendingRISCV64Record
import Proofs.ShellAcceptPendingRISCV64Publish
import Proofs.ShellAcceptPendingRISCV64Convert
namespace Libp2p.ShellAcceptPending.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}

theorem assign (b : Boundary p s base state stop) (h : Held p s state stop state.request t)
    {j : Nat} (hj : j < 16) (fd : Word) :
    Held p s state stop state.request (store p t (state.slot j) fd) := by
  have same : Same (Buffer p state) t (store p t (state.slot j) fd) := by
    refine Same.write b (fun _ _ => rfl) (pendingSlot b hj) ⟨136+8*j,by unfold Args.extent;omega,?_⟩
    simp [Args.slot,word,BitVec.ofNat_add,BitVec.add_assoc]
  have keep (i : Nat) (fit : i+8 ≤ 24) :
      readAt p (store p t (state.slot j) fd) (state.events+word i) = readAt p t (state.events+word i) := by
    apply Same.read same
    rintro x ⟨k,hk,eq⟩
    have lo := b.valid.header
    have bound := b.valid.bounded
    unfold Request.cursor at bound
    exact (b.eventSeparate x ⟨i+k,by omega,by simpa [word,BitVec.ofNat_add,BitVec.add_assoc] using eq⟩).1
  have front := keep 0 (by decide)
  rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at front
  refine ⟨h.valid,rfl,rfl,savedAfter b h.saved same ?_,front.trans h.total,
    (keep 8 (by decide)).trans h.offset,(keep 16 (by decide)).trans h.count,
    h.memory.trans (fun x free => same x (fun ix => free (.inr (.inr ix))))⟩
  intro x hx k hk eq
  exact b.stackSeparate x ⟨k,by omega,eq⟩ hx

theorem finishStep (b : Boundary p s base state stop) (l : Live p s base t 64)
    (sp : t.regs.get? .x2 = some state.frame) (saved : Saved p state stop t)
    {tr : List Observation} {old : Machine} (seen : Prefix p base stop state v tr t)
    (exactMem : t.mem = old.mem) (same : Same (changes p state) s t) :
    Finished p s base state stop v tr old := by
  obtain ⟨u,run,abi,rc,mem⟩ := succeed b l sp saved seen
  exact ⟨u,run,abi,rc,mem.trans exactMem,same.congr mem⟩

theorem commit (b : Boundary p s base state stop) (h : Held p s state stop state.request t)
    {j : Nat} {d : Reply} (sel : reserve state.request = some j) (ok : ¬failed d)
    (l : Live p s base t 55) (c : Chosen state j t) (token : t.regs.get? .x22 = some d.result) :
    Finished p s base state stop t (recordTrace base state state.request j) (published p state d t) := by
  obtain ⟨space,hj,_⟩ := available sel
  obtain ⟨m,recPath,ml,sp,ctx,ev,fd,val,mem⟩ :=
    doRecord b l b.valid rfl space hj c.sp c.ctx c.events c.listener c.slot c.dest token
  have assigned := assign b h hj d.result
  have front := Held.writeRecord b assigned space 0 (by decide) (by decide) 56
  rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at front
  have f1 := Held.writeRecord b front space 8 (by decide) (by decide) 1
  have f2 := Held.writeRecord b f1 space 16 (by decide) (by decide) d.result
  have mh := f2.congr mem
  obtain ⟨u,rest,ul,us,_,_,_,um⟩ :=
    doPublish b ml (q:=state.request) sp ctx ev fd val mh.count
  let a := state.events+16#64
  let count := word state.request.count+56#64
  have sl : Slot state a := listSlot b 16 (by decide) (by decide)
  have lo := b.valid.header
  have enough := b.valid.bounded
  unfold Request.cursor at enough
  have hit {x : Word} (hx : InRange p a 8 x) : InRange p state.events state.request.extent x := by
    obtain ⟨i,hi,eq⟩ := hx
    refine ⟨16 + i,by omega,?_⟩
    simpa only [a,word,BitVec.ofNat_add,BitVec.add_assoc] using eq
  have same : Same (InRange p a 8) m u := by
    have h : Same (InRange p a 8) m (store p m a count) :=
      Same.write b (fun _ _ => rfl) sl ⟨0,by decide,by simp [word]⟩
    exact h.congr um
  have save := savedAfter b mh.saved same
    (fun x hx i hi eq => (b.eventSeparate x (hit hx)).2 ⟨i,by omega,eq⟩)
  refine finishStep b ul us save (recPath.append rest) ?_
    (mh.memory.trans (fun x free => same x (fun ix => free (.inr (.inl (hit ix))))))
  apply Eq.trans um
  simp only [published,reference,sel,Option.bind_some,if_neg ok,newCount,
    Option.isSome_some,↓reduceIte,word,BitVec.ofNat_add,store,dest]
  apply VarintLength.RISCV64.patchWord_mem_congr
  exact mem

end Libp2p.ShellAcceptPending.RISCV64
