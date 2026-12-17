import Requirements.ShellInitRISCV64Equal
import Proofs.ShellInitRISCV64Reject
import Proofs.ShellInitRISCV64Short
import Proofs.ShellInitRISCV64Leave
import Proofs.ShellInitRISCV64Fill
namespace Libp2p.ShellInit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 700000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}

open ShellLayout (Params valid entriesOffset stride)

theorem bounded (base : Address) (state : Args) (q : Params) : cost base state q ≤ 393420 := by
  have leaf : (layoutTrace base state q).length ≤ 27 := by
    unfold layoutTrace ShellLayout.RISCV64.publicTrace ShellLayout.RISCV64.executionPath
    rw [List.length_map]
    split <;> (try split) <;> (try split) <;> (try split) <;> decide
  have slots := events_length (observe:=slotTrace base) (k:=4) (fun _ => rfl) 8 28 (state.ctx+40)
  have records := events_length (observe:=recordTrace base) (k:=6) (fun _ => rfl)
    (stride q) q.capacity.toNat (state.ctx+entriesOffset q)
  by_cases ok : valid q
  · have cap := ok.2.1
    by_cases small : state.size.toNat < required q
    · simp only [cost,route,action,if_pos ok,if_pos small,shortTrace,enterTrace,leaveTrace,List.length_cons,List.length_nil];omega
    · simp only [cost,route,action,if_pos ok,if_neg small,fillTrace,List.length_append,slots,records,enterTrace,beginFillTrace,
        fixedTrace,readyTrace,leaveTrace,List.length_cons,List.length_nil]
      omega
  · simp only [cost,route,action,if_neg ok,rejectTrace,enterTrace,leaveTrace,List.length_cons,List.length_nil];omega

theorem select (b : Boundary p s base state stop) (h : Back p s base state stop v) :
    let q := params p state s
    ∃ u, Prefix p base stop state v (route base state q) u ∧
      Live p s base u 39 ∧ u.regs.get? .x2 = some state.frame ∧
      u.regs.get? .x10 = some (result q state.size 0 none).status ∧
      u.mem = (expected p q state v).mem ∧ Same (Buffer p state) v u := by
  let q := params p state s
  have noWrites {x : Machine} (eq : x.mem = v.mem) : Same (Buffer p state) v x :=
    Same.congr (fun _ _ => rfl : Same (Buffer p state) v v) eq
  dsimp only
  by_cases ok : valid q
  · have status : v.regs.get? .x10 = some 0#64 := by
      rw [h.status,ShellLayout.reference,if_pos ok]; rfl
    by_cases small : state.size.toNat < required q
    · have below : state.size.toNat < (word (required q)).toNat := by
        rw [word,required,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (ShellLayout.contextBytes_fits q ok)]
        exact small
      obtain ⟨u,run,l,sp,rc,mem⟩ := doShort b h.live h.stack status h.context
        (headerRead b h.frame) (h.values ok).1 below
      have bad : action (params p state s) state.size = .short := by
        change action q state.size = .short
        simp [action,ok,small]
      simp only [route,result,expected,bad,reduceCtorEq,↓reduceIte]
      exact ⟨_,run,l,sp,rc,mem,noWrites mem⟩
    · have good : action (params p state s) state.size = .initialize := by
        change action q state.size = .initialize
        simp [action,ok,small]
      simp only [route,result,expected,good,↓reduceIte]
      exact fill b h ⟨ok,Nat.le_of_not_lt small⟩
  · have status : v.regs.get? .x10 = some 2#64 := by
      rw [h.status,ShellLayout.reference,if_neg ok]; rfl
    obtain ⟨u,run,l,sp,rc,mem⟩ := doReject b h.live h.stack status
    have bad : action (params p state s) state.size = .invalid := by
      change action q state.size = .invalid
      simp [action,ok]
    simp only [route,result,expected,bad,reduceCtorEq,↓reduceIte]
    exact ⟨_,run,l,sp,rc,mem,noWrites mem⟩

theorem segment {xs} (h : ClosedExecution base stop (PeerSafe p base state stop) s xs t) :
    Segment base stop (PeerSafe p base state stop) s xs t :=
  ⟨h,fun slots size safe => h.schedule slots size safe⟩

theorem establish {post : Post}
    (claim : ∀ p s base state stop v t,
      Preserved p s state stop t → Frame p state s t → Output p s state v t →
      post p s base state stop v t) : Results post := by
  intro p s base state stop b
  obtain ⟨u,v,first,entry,callee,h⟩ := enter b
  obtain ⟨x,body,live,sp,status,mem,same⟩ := select b h
  have link := stackRead b same 56 (by decide)
  have ra : mappedBytes (p.view x) (state.frame+56#64) 8 = stop := link.trans h.link
  obtain ⟨t,last,stable,pc,ret,stack,rc,final⟩ := doLeave b live sp status ra
  have trace := body.append last
  have run := trace [] t (.done _ (.inl pc))
  rw [List.append_nil] at run
  refine ⟨u,v,t,segment first,entry,callee,segment run,claim _ _ _ _ _ _ _
    ⟨stable,pc,ret,stack⟩ ⟨?_,stable.memory⟩ ⟨h.frame,rc,final.trans mem⟩⟩
  intro a outside
  rw [final,same a (fun hit => outside (.inr hit)),h.frame a (fun hit => outside (.inl hit))]

theorem equal : Discv5.Baseline.Equal requirements := by
  have ref : ReferenceClaim := establish (fun _ _ _ _ _ _ _ _ _ out => out)
  have abi : ABIClaim := establish (fun _ _ _ _ _ _ _ held _ _ => held)
  have safe : MemoryClaim := establish (fun _ _ _ _ _ _ _ _ mem _ => mem)
  have term : TerminationClaim := establish (fun _ _ _ _ _ _ _ _ _ _ => bounded _ _ _)
  have effects : EffectsClaim := establish (fun _ _ _ _ _ _ _ h g f => ⟨h,g,f⟩)
  have pub : PublicTraceClaim := by
    apply establish
    intro p s base state stop v t _ _ _ y eq
    rw [eq]
    exact ⟨rfl,rfl⟩
  exact ⟨ref,abi,safe,term,⟨safe,effects⟩,pub,⟨ref,safe⟩,⟨by decide +kernel,pub⟩,
    effects,ShellLayout.RISCV64.equal⟩

end Libp2p.ShellInit.RISCV64
