import Proofs.ShellUdpReadRISCV64Bridge
namespace Libp2p.ShellUdpRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}

variable {q : Request} {n : Nat} {src : ShellAddress.NativeValue}
open ShellAddress.RISCV64 (value)

theorem convert (b : Boundary p s base state stop) (links : Linked p s base state)
    (space : 2112 ≤ q.room) (h : Held p s state stop q t) (l : Live p s base t 39)
    (c : Cursor state t) (dst : t.regs.get? .x21 = some (dest state q))
    (rc : t.regs.get? .x10 = some (word n))
    (eq : value p t (source state) (lengthPtr state) = src) (fit : src.extent.toNat ≤ 128)
    (seen : Prefix p base stop state v (resultTrace base) t) (old : t.mem = v.mem) :
    ∃ a w x, Run p base state stop v (resultTrace base ++ addressTrace base) a ∧
      a.mem = v.mem ∧ Converted p base state q src a w ∧
      Prefix p base stop state w (testTrace base) x ∧ x.mem = w.mem ∧
      Held p s state stop q x ∧ Cursor state x ∧
      (ShellAddress.reference .linux src = none → Live p s base x 56) ∧
      ((ShellAddress.reference .linux src).isSome → Live p s base x 45 ∧
        x.regs.get? .x21 = some (dest state q) ∧ x.regs.get? .x22 = some (word n)) := by
  obtain ⟨m,ad,ml,sp,ctx,ev,idx,fd,ptr,len,input,sizePtr,output,mem⟩ :=
    doAddress b l (q := q) (n := n) c.sp c.ctx c.events c.index c.socket dst rc
  let a := invoked43 base m
  have stable : Stable p s a :=
    (((ml.stable.put .nextPC _ rfl).put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl
  have pc : a.regs.get? .PC = some (addressBase base) := by
    simp only [a,invoked43,read_put]
  have run : ClosedExecution base stop (PeerSafe p base state stop) v
      (resultTrace base ++ addressTrace base) a :=
    seen _ _ (ad _ _ (callStep43 b ml _ _ (.done _ (.inr (.inr pc)))))
  have ae : a.mem = t.mem := mem
  have val : value p a (source state) (lengthPtr state) = src := by
    simpa only [value,Placement.view,ae] using eq
  have keep (r : Register) (d1 : r ≠ .PC) (d2 : r ≠ .nextPC) (d3 : r ≠ .x1) :
      a.regs.get? r = m.regs.get? r := by
    simp only [a,invoked43,prepared,read_put_other _ _ _ _ d1,read_put_other _ _ _ _ d2,read_put_other _ _ _ _ d3]
  have link : a.regs.get? .x1 = some (base+176) := by
    simp (disch := decide) only [a,invoked43,read_put_other,read_put]
    rfl
  obtain ⟨w,converted,wl,wh,wkeep,code⟩ := bridge b links (h.congr ae) stable space pc
    ((keep .x2 (by decide) (by decide) (by decide)).trans sp)
    ((keep .x10 (by decide) (by decide) (by decide)).trans input)
    ((keep .x12 (by decide) (by decide) (by decide)).trans output)
    ((keep .x11 (by decide) (by decide) (by decide)).trans sizePtr) link val fit
  have wc : Cursor state w := by
    constructor <;> rw [wkeep.registers _ rfl,keep _ (by decide) (by decide) (by decide)] <;> assumption
  have test := branch44 b wl code
  cases ref : ShellAddress.reference .linux src with
  | none =>
    rw [ref,if_pos (by decide)] at test
    refine ⟨a,w,_,segment run,ae.trans old,converted,test,rfl,wh.congr rfl,?_,
      fun _ => wl.jumped,by simp [ref]⟩
    constructor <;> simp (disch := decide) only [jumpAdvanced,prepared,read_put_other,
      wc.sp,wc.ctx,wc.events,wc.index,wc.socket]
  | some addr =>
    rw [ref,if_neg (by simp [ShellAddress.status])] at test
    refine ⟨a,w,_,segment run,ae.trans old,converted,test,rfl,wh.congr rfl,?_,
      by simp [ref],fun _ => ⟨wl.fallen (by decide),?_,?_⟩⟩
    · constructor <;> simp (disch := decide) only [fallthrough,prepared,read_put_other,
        wc.sp,wc.ctx,wc.events,wc.index,wc.socket]
    all_goals
      simp (disch := decide) only [fallthrough,prepared,read_put_other]
      rw [wkeep.registers _ rfl,keep _ (by decide) (by decide) (by decide)]
      assumption

end Libp2p.ShellUdpRead.RISCV64
