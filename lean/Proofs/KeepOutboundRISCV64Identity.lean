import Proofs.KeepOutboundRISCV64Child

namespace Libp2p.KeepOutbound.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline
open Discv5.RISCV64.LinuxRAM hiding Placement
open Reference.KeepOutbound
open VarintLength.RISCV64 (patchWord applyPeerWrites applyPeerWrites_regs put_patch_commute
  mappedBytes_peers patchWord_commute_peers address_offset patchWord_mem_congr)
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000

variable {c : Call} {p : Mapping} {s t u : Machine}
  {saved : Fin 13 → Address} {i j : Fin 83}


variable {ev ev' : Observation} {tr tr' : List Observation}

theorem Step.away (h : Step c s ev t) : s.regs.get? .PC ≠ some c.stop := by
  cases h with
  | caller ne | callee ne => exact ne

theorem notChild {r : Address} {event : ListOutbound.RISCV64.Observation}
    (h : fetchedStep c.base i s t)
    (g : ListOutbound.RISCV64.Step (outboundBase c.base) r event s u) : False := by
  obtain ⟨site,mem,_,pc,_⟩ := g.site
  have left := (site_bounds (show siteAt i ∈ sites from List.getElem_mem i.isLt)).1
  have right := (ListOutbound.RISCV64.site_bounds mem).1
  change (siteAt i).offset + 4 ≤ 202 at left
  change site.offset + 4 ≤ 38 at right
  have eq := Option.some.inj (h.1.symm.trans pc)
  unfold sitePC outboundBase at eq
  bv_omega

private theorem callerSame (a : fetchedStep c.base i s t) (b : fetchedStep c.base j s u) :
    t = u := by
  obtain ⟨_,f,d,r⟩ := a
  obtain ⟨_,f',d',r'⟩ := b
  have inj : ∀ x y, fetchedEncoding x = fetchedEncoding y → x = y := by
    intro x y;cases x <;> cases y <;> simp [fetchedEncoding]
  have same := inj _ _ (EStateM.Result.ok.inj (f.symm.trans f')).1
  rw [same] at d r
  rw [(EStateM.Result.ok.inj (d.symm.trans d')).1] at r
  exact (EStateM.Result.ok.inj (r.symm.trans r')).2

private theorem calleeSame {a b : Address} {x y : ListOutbound.RISCV64.Observation}
    (g : ListOutbound.RISCV64.Step (outboundBase c.base) a x s t)
    (h : ListOutbound.RISCV64.Step (outboundBase c.base) b y s u) : t = u := by
  obtain ⟨_,_,_,_,f,d,r,_⟩ := g.site
  obtain ⟨_,_,_,_,f',d',r',_⟩ := h.site
  have inj : ∀ x y, ListOutbound.RISCV64.Encoding.fetchResult x =
      ListOutbound.RISCV64.Encoding.fetchResult y → x = y := by
    intro x y;cases x <;> cases y <;> simp [ListOutbound.RISCV64.Encoding.fetchResult]
  have same := inj _ _ (EStateM.Result.ok.inj (f.symm.trans f')).1
  rw [same] at d r
  rw [(EStateM.Result.ok.inj (d.symm.trans d')).1] at r
  exact (EStateM.Result.ok.inj (r.symm.trans r')).2

theorem Step.deterministic (a : Step c s ev t) (b : Step c s ev' u) : t = u := by
  cases a with
  | caller _ _ f =>
    cases b with
    | caller _ _ g => exact callerSame f g
    | callee _ g => exact (notChild f g).elim
  | callee _ f =>
    cases b with
    | caller _ _ g => exact (notChild g f).elim
    | callee _ g => exact calleeSame f g

theorem Run.unique (a : Run c s tr t) (b : Run c s tr' u) : t = u ∧ tr.length = tr'.length := by
  induction a generalizing u tr' with
  | done _ returned =>
    cases b with
    | done => exact ⟨rfl,rfl⟩
    | next h _ => exact (h.away returned).elim
  | next h _ ih =>
    cases b with
    | done _ returned => exact (h.away returned).elim
    | next g rest =>
      obtain rfl := h.deterministic g
      obtain ⟨eq,n⟩ := ih rest
      exact ⟨eq,congrArg Nat.succ n⟩

end Libp2p.KeepOutbound.RISCV64
