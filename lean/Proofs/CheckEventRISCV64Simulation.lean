import Proofs.CheckEventRISCV64Group0
import Proofs.CheckEventRISCV64Group1
import Proofs.CheckEventRISCV64Group2
import Proofs.CheckEventRISCV64Group3
import Proofs.CheckEventRISCV64Group4
import Proofs.CheckEventRISCV64Group5
import Proofs.CheckEventRISCV64Group6
import Proofs.CheckEventRISCV64Group7
import Proofs.CheckEventRISCV64Group8
import Proofs.CheckEventRISCV64Group9
import Proofs.CheckEventRISCV64Group10
import Proofs.CheckEventRISCV64Group11
import Proofs.CheckEventRISCV64Group12

noncomputable section
namespace Libp2p.CheckEvent.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open VarintLength.RISCV64 (patchWord)

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


theorem advances (e : Boundary c p s) (g : Gate) :
    Advances c p s g := by
  cases g with
  | g0 => exact advanceBlock0 e
  | g2 => exact advanceBlock2 e
  | g4 => exact advanceBlock4 e
  | g5 => exact advanceBlock5 e
  | g7 => exact advanceBlock7 e
  | g9 => exact advanceBlock9 e
  | g10 => exact advanceBlock10 e
  | g11 => exact advanceBlock11 e
  | g13 => exact advanceBlock13 e
  | g14 => exact advanceBlock14 e
  | g16 => exact advanceBlock16 e
  | g17 => exact advanceBlock17 e
  | g18 => exact advanceBlock18 e
  | g20 => exact advanceBlock20 e
  | g21 => exact advanceBlock21 e
  | g22 => exact advanceBlock22 e
  | g24 => exact advanceBlock24 e
  | g26 => exact advanceBlock26 e
  | g28 => exact advanceBlock28 e
  | g29 => exact advanceBlock29 e
  | g30 => exact advanceBlock30 e
  | g32 => exact advanceBlock32 e
  | g33 => exact advanceBlock33 e
  | g34 => exact advanceBlock34 e
  | g36 => exact advanceBlock36 e
  | g37 => exact advanceBlock37 e
  | g38 => exact advanceBlock38 e
  | g40 => exact advanceBlock40 e
  | g42 => exact advanceBlock42 e
  | g43 => exact advanceBlock43 e
  | g46 => exact advanceBlock46 e
  | g48 => exact advanceBlock48 e
  | g49 => exact advanceBlock49 e
  | g51 => exact advanceBlock51 e
  | g52 => exact advanceBlock52 e
  | g53 => exact advanceBlock53 e
  | g55 => exact advanceBlock55 e
  | g56 => exact advanceBlock56 e
  | g59 off n => exact advanceBlock59 e off n
  | g60 off n => exact advanceBlock60 e off n
  | g62 off n => exact advanceBlock62 e off n
  | g63 off n => exact advanceBlock63 e off n
  | g65 off n pos len => exact advanceBlock65 e off n pos len
  | g67 off n pos len => exact advanceBlock67 e off n pos len
  | g70 off n => exact advanceBlock70 e off n
  | g74 => exact advanceBlock74 e
  | g76 => exact advanceBlock76 e
  | g77 => exact advanceBlock77 e
  | g78 => exact advanceBlock78 e
  | g81 => exact advanceBlock81 e
  | g83 => exact advanceBlock83 e
  | g84 => exact advanceBlock84 e
  | g86 => exact advanceBlock86 e
  | g87 => exact advanceBlock87 e
  | g89 => exact advanceBlock89 e
  | g90 => exact advanceBlock90 e
  | g92 => exact advanceBlock92 e
  | g93 => exact advanceBlock93 e
  | g95 => exact advanceBlock95 e
  | g97 => exact advanceBlock97 e
  | g98 => exact advanceBlock98 e
  | g100 => exact advanceBlock100 e
  | g101 => exact advanceBlock101 e
  | g103 => exact advanceBlock103 e
  | g105 => exact advanceBlock105 e
  | g106 => exact advanceBlock106 e
  | g107 => exact advanceBlock107 e
  | g109 => exact advanceBlock109 e
  | g110 => exact advanceBlock110 e
  | g112 => exact advanceBlock112 e
  | g113 => exact advanceBlock113 e
  | g115 => exact advanceBlock115 e
  | g120 => exact advanceBlock120 e
  | g121 => exact advanceBlock121 e
  | g123 => exact advanceBlock123 e
  | g124 => exact advanceBlock124 e
  | g125 => exact advanceBlock125 e
  | g127 => exact advanceBlock127 e
  | g128 => exact advanceBlock128 e
  | g130 => exact advanceBlock130 e
  | g131 => exact advanceBlock131 e
  | g132 => exact advanceBlock132 e
  | g134 => exact advanceBlock134 e
  | g135 => exact advanceBlock135 e
  | g137 => exact advanceBlock137 e
  | g138 => exact advanceBlock138 e
  | g139 => exact advanceBlock139 e
  | g141 => exact advanceBlock141 e
  | g142 => exact advanceBlock142 e
  | g143 => exact advanceBlock143 e
  | g145 => exact advanceBlock145 e
  | g146 => exact advanceBlock146 e
  | g148 => exact advanceBlock148 e
  | g150 => exact advanceBlock150 e
  | g151 => exact advanceBlock151 e
  | g152 => exact advanceBlock152 e
  | g154 => exact advanceBlock154 e
  | g155 => exact advanceBlock155 e
  | g158 => exact advanceBlock158 e
  | g160 => exact advanceBlock160 e
  | g161 => exact advanceBlock161 e
  | g163 => exact advanceBlock163 e
  | g165 => exact advanceBlock165 e
  | g166 => exact advanceBlock166 e
  | g168 => exact advanceBlock168 e
  | g169 => exact advanceBlock169 e
  | g171 => exact advanceBlock171 e
  | g173 => exact advanceBlock173 e
  | g174 => exact advanceBlock174 e
  | g175 => exact advanceBlock175 e
  | g177 => exact advanceBlock177 e
  | g178 => exact advanceBlock178 e
  | g180 => exact advanceBlock180 e
  | g185 => exact advanceBlock185 e
  | g186 => exact advanceBlock186 e
  | g190 => exact advanceBlock190 e
  | g191 => exact advanceBlock191 e
  | g195 => exact advanceBlock195 e
  | g196 => exact advanceBlock196 e
  | g198 => exact advanceBlock198 e
  | g199 => exact advanceBlock199 e
  | g200 => exact advanceBlock200 e
  | g202 => exact advanceBlock202 e
  | g203 => exact advanceBlock203 e
  | g205 => exact advanceBlock205 e
  | g206 => exact advanceBlock206 e
  | g208 => exact advanceBlock208 e
  | g210 => exact advanceBlock210 e
  | g211 => exact advanceBlock211 e
  | g212 => exact advanceBlock212 e
  | g214 => exact advanceBlock214 e
  | g215 => exact advanceBlock215 e
  | g217 => exact advanceBlock217 e
  | g219 => exact advanceBlock219 e
  | bad => intro _ _ _ h; exact False.elim (show False from h)
  | ok => intro _ _ _ h; exact False.elim (show False from h)
  | address => intro _ _ _ h; exact False.elim (show False from h)

theorem realize (e : Boundary c p s) {x : Machine} {g z : Gate} {xs : List Gate}
    (walk : Walk c.a.q g xs z) (seen : Seen c.a.q g) (h : AtGate c p s x t g) :
    ∃ u, Segment c.base c.caller t (xs.flatMap (events c)) u ∧ AtGate c p s x u z := by
  induction walk generalizing t with
  | done => exact ⟨t,.done _,h⟩
  | more edge _ ih =>
    obtain ⟨w,run,post⟩ := advances e _ seen edge.safe h
    rw [edge.next] at post
    obtain ⟨previous,prefixWalk⟩ := seen
    obtain ⟨u,rest,last⟩ := ih ⟨previous ++ [_], prefixWalk.append (.more edge (.done _))⟩ post
    exact ⟨u,run.append rest,last⟩

theorem traceBound (c : Call) (xs : List Gate) :
    (xs.flatMap (events c)).length ≤ 8 * xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons g gs ih =>
    have := blockBound c g
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    omega

end Libp2p.CheckEvent.RISCV64
