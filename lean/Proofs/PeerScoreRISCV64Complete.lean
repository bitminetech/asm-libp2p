import Proofs.PeerScoreRISCV64Compute
import Proofs.PeerScoreRISCV64Restore
import Proofs.VarintLengthRISCV64Output
noncomputable section
namespace Libp2p.PeerScore.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Discv5.Baseline
open Discv5.RISCV64.LinuxRAM
open Binary64 (File)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
variable {c : Call} {p : Mapping} {s t u : Machine} {f : File}



def storeEvents (c : Call) := [event c.base 149 (some (c.a.output,8))]

theorem publish (e : Boundary c p s) (l : Live c p s t 149) (fr : Frame c p s t)
    (f : File) (out : t.regs.get? .x24 = some c.a.output) :
    ∃ u, Segment c.base c.caller t f (storeEvents c) u f ∧ Live c p s u 150 ∧ Frame c p s u ∧
      u.mem = (storeWord p t c.a.output (f 0)).mem := by
  have addr : c.a.output + sign_extend (m:=64) (0 : BitVec 12) = c.a.output :=
    BitVec.add_zero _
  obtain ⟨edge,live⟩ := l.storeD (j:=150) f e 0 (.Regidx 24) 0 rfl
    (.inr rfl) e.geometry.outputAligned addr
    (YamuxEmit.RISCV64.reg24 _ _ ((prepare_read (by decide)).trans out)) rfl rfl
  let u := storeAdvanced p c.base 149 t c.a.output (f 0)
  have mem : u.mem = (storeWord p t c.a.output (f 0)).mem := rfl
  have ev : observe c.base (siteAt 149) t = event c.base 149 (some (c.a.output,8)) := by
    change (⟨_,_,(t.regs.get? .x24).map fun v => (v + 0#64,8)⟩ : Observation) = _
    rw [out]
    simp only [Option.map_some,BitVec.add_zero]
    rfl
  refine ⟨u,?_,live,⟨(fr.same.store e (.inr rfl) (f 0)).later mem,?_,
    (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans fr.sp⟩,mem⟩
  · unfold storeEvents
    rw [← ev];exact edge (.done _ _)
  · apply fr.saved.later
    intro j bound aligned
    rw [slotMem mem]
    apply MplexHeader.RISCV64.mapped_outside_word
    intro a ha b hb eq
    rw [e.flat,e.flat] at eq
    exact e.stackApart _ (e.slot _ (c.localAt j (by omega) aligned) _ ⟨a,ha,rfl⟩)
      (.inr (.inr ⟨b,hb,eq⟩))

def events (c : Call) :=
  computeEvents c ++ storeEvents c ++ restoreEvents c ++ [event c.base 165]

theorem complete (e : Boundary c p s) (lib : Linked c p s) (f : File) :
    ∃ u g, Path c s f (events c) u g ∧ Stable p s u ∧ Same c p s u ∧
      Restored c s u ∧ u.regs.get? .PC = some c.caller ∧
      (∀ i < 8, (p.view u).byteAt (c.a.output + word i) =
        (((reference .riscv64 c.a.q).2 >>> (8 * i)).setWidth 8)) := by
  obtain ⟨a,g,r1,l1,k1,out,val⟩ := compute e lib f
  obtain ⟨b,r2,l2,k2,write⟩ := publish e l1 k1 g out
  obtain ⟨d,r3,l3,mem,regs⟩ := restore e l2 k2 g
  obtain ⟨u,r4,st,pc,unchanged,restored⟩ := finish e l3 g regs
  have same := k2.same.later (unchanged.trans mem)
  refine ⟨u,g,((r1.append (.localSteps r2)).append (.localSteps r3)).append (.localSteps r4),
    st,same,restored,pc,?_⟩
  intro i hi
  have byte := VarintLength.RISCV64.patchWord_byte a (p.physical c.a.output) (g 0) i hi
  unfold storeWord at write
  rw [← write,← mem,← unchanged,val,e.flat] at byte
  change (u.mem[(p.physical (c.a.output + word i)).toNat]?).getD 0 = _
  rw [e.flat,byte]
  rfl

end Libp2p.PeerScore.RISCV64
