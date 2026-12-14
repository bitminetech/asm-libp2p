import Proofs.KeepOutboundRISCV64Address
import Proofs.KeepOutboundRISCV64CellState
import Proofs.KeepOutboundRISCV64Forward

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


variable {x y n : Nat} {ps : List Peer} {bit : Bool}

def swapTrace (c : Call) (x y : Nat) :=
  [56,57,58,59].map (eventAt c) ++
    [atCell c 60 false x,atCell c 61 false y,atCell c 62 true y,atCell c 63 true x,eventAt c 64,
     eventAt c 65,eventAt c 66]

theorem swap (e : Entry c p s saved) (h : Body c p s saved ⟨.reverse,ps,x,y,n⟩ t)
    (live : Live c p s t 56) (hx : x < c.input.peers.length) (hy : y < c.input.peers.length) :
    ∃ u, Prefix c p t (swapTrace c x y) u ∧ Inv c p s saved ⟨.forward,exchange ps (y,x),x+1,y,n+1⟩ u := by
  obtain ⟨m,path,l60,b,ax,ay⟩ := addresses e h live
  have len : ps.length = c.input.peers.length := b.data.perm.length_eq
  let vx := ps[x]'(by omega)
  let vy := ps[y]'(by omega)
  have xi : ps[x]? = some vx := List.getElem?_eq_getElem _
  have yi : ps[y]? = some vy := List.getElem?_eq_getElem _
  let m1 := advance c.base 60 m .x7 (vx.setWidth 64)
  have a60 := loadCell e l60 .x5 .x7 rfl hx ax (b.data.contents _ _ xi)
  have l61 : Live c p s m1 61 := live_advance l60 _ _ rfl
  have b1 := b.temp 60 .x7 (vx.setWidth 64) (by decide)
  let m2 := advance c.base 61 m1 .x28 (vy.setWidth 64)
  have a61 := loadCell e l61 .x6 .x28 rfl hy (advance_keeps (by decide) ay) (b1.data.contents _ _ yi)
  have l62 : Live c p s m2 62 := live_advance l61 _ _ rfl
  have b2 := b1.temp 61 .x28 (vy.setWidth 64) (by decide)
  let m3 := storeCell c p 62 m2 y vx
  have a62 := writeCell (v:=vx) e l62 .x7 .x6 rfl hy (advance_keeps (by decide) (advance_keeps (by decide) ay))
    (advance_keeps (by decide) (advance_get _ _ _ _ _))
  have l63 : Live c p s m3 63 := liveCell e l62 hy vx rfl
  let m4 := storeCell c p 63 m3 x vy
  have a63 := writeCell (v:=vy) e l63 .x28 .x5 rfl hx (keepCell (advance_keeps (by decide) (advance_keeps (by decide) ax)))
    (keepCell (advance_get _ _ _ _ _))
  have l64 : Live c p s m4 64 := liveCell e l63 hx vy rfl
  let m5 := advance c.base 64 m4 .x20 (N (n+1))
  have a64 : ClosedStep c p 64 m4 m5 :=
    closed_addi e l64 .x20 .x20 1 rfl (keepCell (keepCell b2.total)) (N_inc n) rfl
  have l65 : Live c p s m5 65 := live_advance l64 _ _ rfl
  have last : Body c p s saved ⟨.forward,exchange ps (y,x),x,y,n+1⟩ m5 :=
    ⟨(swapData e b2.data hx hy xi yi).same rfl,
     advance_keeps (by decide) (keepCell (keepCell b2.sp)),
     advance_keeps (by decide) (keepCell (keepCell b2.array)),
     advance_keeps (by decide) (keepCell (keepCell b2.held)),
     advance_keeps (by decide) (keepCell (keepCell b2.size)),
     advance_get _ _ _ _ _,
     advance_keeps (by decide) (keepCell (keepCell b2.forward)),
     fun _ => advance_keeps (by decide) (keepCell (keepCell (b2.reverse (by intro bad; cases bad)))),
     advance_keeps (by decide) (keepCell (keepCell b2.quota)),
     advance_keeps (by decide) (keepCell (keepCell b2.node))⟩
  obtain ⟨u,r,hf⟩ := skipToHead e last l65
  exact ⟨u,path.append (.next a60 (.next a61 (.next a62 (.next a63 (.next a64 r))))),hf⟩

end Libp2p.KeepOutbound.RISCV64
