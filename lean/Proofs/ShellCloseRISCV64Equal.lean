import Proofs.ShellCloseRISCV64Summary
namespace Libp2p.ShellClose.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}

theorem establish {post : Post}
    (claim : ∀ p s base state stop t, Boundary p s base state stop →
      Preserved p s state stop t → Frame p state s t → Output p s state t →
      post p s base state stop t) : Results post := by
  intro p s base state stop b
  have live : Live p s base s 0 := ⟨Stable.refl _ _,b.image,by simpa [sitePC,siteAt,sites] using b.pc⟩
  obtain ⟨u,first,here,sp,ptr,num,inc,mem⟩ :=
    doEnter b live b.returnPointer b.stack b.statePointer b.header
  have cap := b.header
  have h32 : Covers state.ctx state.size.toNat (state.ctx+32) := ⟨32,by omega,rfl⟩
  have h96 : Covers state.ctx state.size.toNat (state.ctx+96) := ⟨96,by omega,rfl⟩
  have g32 := update b (startOK b) h32 (addAlign b.stateAligned 32 (by decide)) 0
  have g96 := update b g32 h96 (addAlign b.stateAligned 96 (by decide)) 0
  have ok : Good p s state stop (counts (store p) s state.ctx) u := g96.congr mem
  have span : ShellClose.Span state.ctx state.size.toNat (state.ctx+40) 0 24 :=
    by rw [ShellClose.Span,if_pos rfl];exact ⟨by decide,cap,rfl⟩
  unfold fixedPlan fixedSlots
  refine walk b 24 _ _ _ _ _ (addAlign b.stateAligned 40 (by decide)) (by decide)
    span (by decide) (afterCounts b) ok first here ⟨sp,ptr,num,inc⟩ ?_
  intro y tr v lo head atSwitch stk zero good track done
  have field (i : Nat) (fit : i+8 ≤ state.size.toNat) (need : Needed lo i) :
      readAt p v (state.ctx+word i) = readAt p s (state.ctx+word i) := by
    have hit : Covers state.ctx state.size.toNat (state.ctx+word i) := ⟨i,fit,rfl⟩
    exact (readAgree b good hit).trans (track i fit need)
  have entries := (field 88 (by omega) (by simp [Needed])).trans b.entriesRead
  have capacity := (field 8 (by omega) (by simp [Needed])).trans b.countRead
  have stride := (field 24 (by omega) (by simp [Needed])).trans b.strideRead
  obtain ⟨x,jump,next,xs,xa,xn,xd,eq⟩ := doSwitch b atSwitch stk zero good.save.1 entries capacity stride cap
  have lower := b.step.1
  have ne : state.stride ≠ 0 := by intro eq; simp [eq] at lower
  have second : ShellClose.Span state.ctx state.size.toNat (state.ctx+state.entries) state.stride state.capacity := by
    rw [ShellClose.Span,if_neg ne]
    exact ⟨lower,state.entries.toNat,b.startOffset.1,b.span,by simp [word]⟩
  have ge : lo ≤ index state.ctx (state.ctx+state.entries) := by
    rw [done rfl,index,BitVec.add_comm state.ctx,BitVec.add_sub_cancel]
    exact b.startOffset.1
  have aligned : (state.ctx+state.entries).toNat%8 = 0 := by
    have := b.startOffset.2
    have align := b.stateAligned
    rw [BitVec.toNat_add]
    omega
  unfold dynamicPlan dynamicSlots
  refine walk b _ _ _ _ _ _ aligned b.step.2 second b.count.2 ?_ (good.congr eq)
    (head.append jump) ?_ ⟨xs,xa,xn,xd⟩ ?_
  · intro j hj need
    apply track j hj
    unfold Needed at need ⊢
    omega
  · rw [if_neg (Nat.ne_of_gt b.count.1)]
    exact next
  · intro q events z _ tail last stack step valid _ _
    obtain ⟨w,path,leave,ws,wmem⟩ := doDone b last stack step valid.save.1 ne
    obtain ⟨t,exit,stable,pc,ra,sp,rc,final⟩ := doLeave b leave ws (valid.congr wmem).save.2
    have trace := tail.append (path.append exit)
    have run := trace [] t (.done _ (.inl pc))
    rw [List.append_nil] at run
    have result := valid.congr (final.trans wmem)
    exact ⟨t,segment run,claim _ _ _ _ _ _ b ⟨stable,pc,ra,sp⟩ ⟨result.frame,stable.memory⟩ ⟨rc,result.same⟩⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have ref : ReferenceClaim := establish (fun _ _ _ _ _ _ _ _ _ out => out)
  have abi : ABIClaim := establish (fun _ _ _ _ _ _ _ held _ _ => held)
  have safe : MemoryClaim := establish (fun _ _ _ _ _ _ _ _ mem _ => mem)
  have term : TerminationClaim := establish (fun _ _ _ _ _ _ b _ _ _ => bounded b)
  have effects : EffectsClaim := establish (fun _ _ _ _ _ _ b h g f => ⟨h,g,f,ordered b⟩)
  have pub : PublicTraceClaim := by
    apply establish
    intro p s base state stop t _ _ _ _ y eq1 eq2
    unfold fixedPlan dynamicPlan
    rw [eq1,eq2]
    exact ⟨rfl,rfl⟩
  exact ⟨ref,abi,safe,term,⟨safe,effects⟩,pub,⟨ref,safe⟩,⟨by decide +kernel,pub⟩,effects⟩

end Libp2p.ShellClose.RISCV64
