import Proofs.ShellFlushRISCV64AfterMove
namespace Libp2p.ShellFlush.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}

variable {r : Result} {y : Machine} {tr : List Observation}

theorem moving (b : Boundary p s base state stop) (linked : Linked p s base state)
    (space : 64 ≤ state.request.room) (fit : r.sent ≤ state.used) (pos : r.sent ≠ 0)
    (ok : r.error = 0) (status : r.status = 0)
    (path : Prefix p base stop state y tr t) (l : Live p s base t 37)
    (cur : Cursor state t r.sent r.error) (saved : Saved p state stop t)
    (same : Same (Temp p state) s t) :
    report p base state stop r (arrived p s state stop r) y tr := by
  rw [report,if_neg (show ¬r.error ≠ 0 from fun bad => bad ok),if_neg pos]
  have branch := branch37 b l cur.sent
  rw [if_neg (notZero (Nat.pos_of_ne_zero pos) (by have := b.limit;omega))] at branch
  have c := cur.fallen base 37
  obtain ⟨u,pre,live,a2,a9,a18,a20,a19,a21,a,d,e,mem⟩ :=
    doCompact b (l.fallen rfl) c.sp c.entry c.events c.used c.sent (by rw [ok] at c; exact c.error)
  let f := fallthrough base 37 t
  have args : u.mem = (moveArgs p state r.sent f).mem := by
    simpa only [moveArgs,word,BitVec.ofNat_eq_ofNat,BitVec.add_assoc,
      show 112#64+8#64 = 120#64 from rfl,show 112#64+16#64 = 128#64 from rfl,
      show 112#64+24#64 = 136#64 from rfl,show 112#64+32#64 = 144#64 from rfl,
      show 112#64+40#64 = 152#64 from rfl] using mem
  have saves : Saved p state stop f := saved.congr rfl
  have setup := moveSetup b saves args
  have job := moveJob b saves args
  have hu := (same.congr (v := f) rfl).trans setup.2.1
  have call := compactEntry b linked live hu a d e fit job
  let x := invoked49 base u
  have pc : x.regs.get? .PC = some (moveBase base) := by unfold x;rw [invoked49,read_put]
  have steps : Prefix p base stop state y (tr ++ compactTrace base state) x :=
    path.append (branch.append (pre.append (callStep49 b live)))
  have run := segment (steps [] x (.done _ (.inr (.inr (.inl pc)))))
  rw [List.append_nil] at run
  have actual : Copy.RISCV64.readCopyJob p x (descriptor state) = fields state r.sent := job
  obtain ⟨v,serial,frame,_,bytes⟩ := compacted b fit call actual
  refine ⟨x,run,call,by rw [actual];exact jobValue b fit,v,serial,?_⟩
  have hx : Same (Temp p state) s x := hu.congr rfl
  have sx : Saved p state stop x := setup.1.congr rfl
  have changed := bodySame frame
  have moved := shiftBytes b linked hx changed bytes
  have sv := sx.keep (changed.monotone (fun y hit temp => b.stackSeparate y temp (bodyInside hit)))
  have all := hx.allOwned.trans (changed.monotone (fun _ hit => .inr (.inl (bodyInside hit))))
  have holds : Holds p s state stop v v := ⟨fun _ _ => rfl,sv,all⟩
  have lv : Live p s base v 50 := ⟨extended (invoked49Stable live.stable) frame.stable,
    afterWrite b linked all,serial.1.returned⟩
  have head := Header.keep b (Header.fromTemp b hx) changed
    (fun y hit body => (b.eventSeparate y hit).1 (bodyInside body))
  have id := (bodyHandle b changed).trans (Meta.start b hx).handle
  have z2 := (frame.stable.1.registers .x2 rfl).trans
    ((invoked49Regs (base := base) (t := u) .x2 (by decide) (by decide) (by decide)).trans a2)
  have z9 := (frame.stable.1.registers .x9 rfl).trans
    ((invoked49Regs (base := base) (t := u) .x9 (by decide) (by decide) (by decide)).trans a9)
  have z18 := (frame.stable.1.registers .x18 rfl).trans
    ((invoked49Regs (base := base) (t := u) .x18 (by decide) (by decide) (by decide)).trans a18)
  have z20 := (frame.stable.1.registers .x20 rfl).trans
    ((invoked49Regs (base := base) (t := u) .x20 (by decide) (by decide) (by decide)).trans a20)
  have z19 := (frame.stable.1.registers .x19 rfl).trans
    ((invoked49Regs (base := base) (t := u) .x19 (by decide) (by decide) (by decide)).trans a19)
  have z21 := (frame.stable.1.registers .x21 rfl).trans
    ((invoked49Regs (base := base) (t := u) .x21 (by decide) (by decide) (by decide)).trans a21)

  exact afterMove b linked space fit pos ok status lv z2 z9 z18 z20 z19 z21 holds head id moved

end Libp2p.ShellFlush.RISCV64
