import Proofs.ShellInitRISCV64Cache
import Proofs.ShellInitRISCV64Enter
namespace Libp2p.ShellInit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}

open ShellLayout (Params valid)
open ShellLayout.RISCV64 (callParams)

theorem layoutPC {base stop : Word} {xs} (run : ShellLayout.RISCV64.FirstReturn base stop s xs t) :
    t.regs.get? .PC = some stop := by
  induction run with
  | done _ h => exact h
  | next _ _ _ _ _ _ _ _ ih => exact ih

theorem extend (h : Stable p s t) (g : ShellLayout.RISCV64.Stable p t u) :
    Stable p s u := by
  refine h.trans ⟨?_,g.1.tags,g.1.effects,g.1.cycles,g.1.choices,g.2⟩
  intro reg ok
  apply g.1.registers
  cases reg <;> first | rfl | contradiction

theorem codeAfter (b : Boundary p s base state stop) (h : Same (Temp p state) s t) :
    ImageMapped (p.view t) base := by
  intro i hi
  have fit : image.length ≤ executableExtent := by decide +kernel
  have separate : ¬Temp p state (p.physical (base+word i)) := by
    rintro ⟨j,hj,eq⟩
    have slot := scratch b (j/8*8) (by omega) (by omega)
    apply b.outputCodeApart _ slot i (by omega) (j%8) (by omega)
    rw [← b.contiguous _ slot _ (by omega),eq,BitVec.add_assoc,← BitVec.ofNat_add]
    rw [show j/8*8 + j%8 = j by omega]
  exact Eq.trans (congrArg (fun x : Option (BitVec 8) => x.getD 0) (h _ separate)) (b.image i hi)

structure Back (p : Placement) (s : Machine) (base : Address) (state : Args) (stop : Address)
    (v : Machine) : Prop where
  live : Live p s base v 5
  stack : v.regs.get? .x2 = some state.frame
  status : v.regs.get? .x10 = some (ShellLayout.reference (params p state s)).status
  frame : Same (Temp p state) s v
  context : mappedBytes (p.view v) (state.frame+48) 8 = state.ctx
  link : mappedBytes (p.view v) (state.frame+56) 8 = stop
  values : valid (params p state s) → Values p state v (params p state s)

theorem enter (b : Boundary p s base state stop) :
    ∃ u v, ClosedExecution base stop (PeerSafe p base state stop) s (enterTrace base state) u ∧
      ShellLayout.RISCV64.Entry p u (layoutBase base) state.input state.frame (resume base) ∧
      ShellLayout.RISCV64.ClosedExecution (layoutBase base) (resume base)
        (ShellLayout.RISCV64.PeerSafe p (layoutBase base) state.input state.frame) u
        (ShellLayout.RISCV64.publicTrace (layoutBase base) state.input state.frame (params p state s)) v ∧
      Back p s base state stop v := by
  have live : Live p s base s 0 := ⟨Stable.refl _ _,b.image,by simpa [sitePC,siteAt,sites] using b.pc⟩
  obtain ⟨u,first,safe,pc,ra,sp,arg,out,mem⟩ := doEnter b live b.returnPointer b.stack b.paramPointer b.statePointer
  have frame := (savedFrame b).congr mem
  have leaf : ShellLayout.RISCV64.Entry p u (layoutBase base) state.input state.frame (resume base) := by
    refine ⟨b.leaf _ safe,?_,b.inputExtent,?_,b.resumeX,?_,arg,out,ra⟩
    · intro i hi
      have free : ¬Temp p state (p.physical (layoutBase base + word i)) :=
        fun h => b.leafSeparate _ (.inl h) ⟨i,hi,rfl⟩
      exact Eq.trans (congrArg (fun x : Option (BitVec 8) => x.getD 0) (frame _ free)) (b.leafImage i hi)
    · change state.frame.toNat + 48 ≤ 2^64
      rw [Args.frame,BitVec.toNat_sub_of_le (by rw [BitVec.le_def];exact b.reserve)]
      change state.sp.toNat - 64 + 48 ≤ 2^64
      omega
    · simpa [ShellLayout.RISCV64.sitePC,ShellLayout.RISCV64.siteAt,ShellLayout.RISCV64.sites] using pc
  obtain ⟨v,run,preserved,status,layout⟩ := ShellLayout.RISCV64.refinement leaf
  have back : v.regs.get? .PC = some (resume base) := layoutPC run.serial
  have same : callParams p u state.input = params p state s := savedInput b frame
  rw [ShellLayout.RISCV64.referenceMemory,same] at layout
  rw [same] at run status
  have sp' := (preserved.1.registers .x2 rfl).trans sp
  have pc' : v.regs.get? .PC = some (sitePC base 5) := back
  have stable := extend safe preserved
  obtain ⟨context,link⟩ := savedValues b mem
  refine ⟨u,v,first [] _ (.done _ (.inr pc)),leaf,run,?_⟩
  by_cases ok : valid (params p state s)
  · rw [ShellLayout.reference,if_pos ok] at layout
    have eq : v.mem = (cache p state u (params p state s)).mem := by
      simpa [ShellLayout.RISCV64.writeLayout,ShellLayout.RISCV64.fieldAt,ShellLayout.RISCV64.layoutWord,
        cache,store,required,word,Fin.val_ofNat,BitVec.add_zero] using layout
    have temp := (cacheFrame (q:=params p state s) b frame).congr eq
    refine ⟨⟨stable,codeAfter b temp,pc'⟩,sp',status,temp,?_,?_,?_⟩
    all_goals try intro
    all_goals have all := cacheValues b (params p state s) u
    all_goals simp only [Values,ShellLayout.RISCV64.MemStable.view eq]
    · exact all.2.1.trans context
    · exact all.2.2.trans link
    · exact all.1
  · rw [ShellLayout.reference,if_neg ok] at layout
    have eq : v.mem = u.mem := layout
    have temp := frame.congr eq
    refine ⟨⟨stable,codeAfter b temp,pc'⟩,sp',status,temp,?_,?_,?_⟩
    · rw [ShellLayout.RISCV64.MemStable.view eq];exact context
    · rw [ShellLayout.RISCV64.MemStable.view eq];exact link
    · exact fun h => False.elim (ok h)

end Libp2p.ShellInit.RISCV64
