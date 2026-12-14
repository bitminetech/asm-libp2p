import Proofs.MuxFindRISCV64Iteration
import Proofs.ShellAddressRISCV64Operands
namespace Libp2p.MuxFind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
set_option maxRecDepth 4500
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

open Libp2p.ShellAddress.RISCV64 (aligned_at)



structure Found (s t : Machine) (out v : Address) : Prop where
  mem : t.mem = s.mem
  outAt : t.regs.get? .x12 = some out
  result : t.regs.get? .x6 = some v

theorem traverse {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} {rows : List Entry} (b : Boundary p s base state query out stop q)
    (live : Live p s base t 6) (inv : Saved s t state out q)
    (cur : t.regs.get? .x14 = some (headIndex rows))
    (sub : ∀ e ∈ rows, e ∈ q.chain)
    (data : ChainAt (fun a => mappedBytes (p.view s) a 8) state q rows) :
    ∃ u, Prefix p base stop state query out q t (loopTrace base state q rows) u ∧
      Live p s base u 18 ∧ Found s u out (lookup q rows) := by
  induction rows generalizing t with
  | nil =>
    have h6 := test6 b live cur inv.none
    rw [if_pos (show headIndex [] = sentinel from rfl)] at h6
    let m17 := jumpAdvanced base 6 t (sitePC base 17)
    have l17 : Live p s base m17 17 := live.jumped
    have h17 := constant_prefix b l17.stable l17.image 17 l17.pc (.Regidx 6) .x6
      (by decide) rfl 0 rfl put6
    rw [observe_quiet _ _ _ (by decide)] at h17
    refine ⟨_,h6.append h17,l17.written .x6 _ rfl rfl,inv.mem,?_,?_⟩
    · simp (disch := decide) only [m17,writeAdvanced,jumpAdvanced,finishAt,prepared,read_put_other,inv.outAt]
    · exact read_written_same _ _ _ _ _ (by decide)
  | cons e es ih =>
    have inside := sub e List.mem_cons_self
    obtain ⟨id,flags,next,rest⟩ := data
    obtain ⟨u,pre,atID,candidate⟩ := getID b live inv inside cur id
    have skip {a : Machine} (l : Live p s base a 15) (c : Candidate s a state out q e) :
        ∃ w, Prefix p base stop state query out q a
          (nextTrace base (record state q e) ++ loopTrace base state q es) w ∧
          Live p s base w 18 ∧ Found s w out (lookup q es) := by
      obtain ⟨v,hop,atNext,saved,key⟩ := getNext b l c inside next
      obtain ⟨w,tail,atExit,found⟩ := ih atNext saved key (fun f h => sub f (.tail _ h)) rest
      exact Exists.intro w (And.intro (hop.append tail) (And.intro atExit found))
    by_cases ident : e.id = q.id
    · rw [if_pos ident] at atID
      obtain ⟨v,side,atSide,checked⟩ := getSide b atID candidate inside flags
      by_cases bit : (e.flags &&& 1#64) = q.side
      · rw [if_pos bit] at atSide
        refine ⟨v,?_,atSide,checked.mem,checked.outAt,?_⟩
        · simpa [loopTrace,scan,qualifies,ident,bit,idTrace,sideTrace] using pre.append side
        · simpa [lookup_cons,qualifies,ident,bit] using checked.result
      · rw [if_neg bit] at atSide
        obtain ⟨w,tail,done,found⟩ := skip atSide checked
        refine ⟨w,?_,done,?_⟩
        · simpa [loopTrace,scan,qualifies,ident,bit,idTrace,sideTrace,nextTrace] using
            pre.append (side.append tail)
        · simpa [lookup_cons,qualifies,ident,bit] using found
    · rw [if_neg ident] at atID
      obtain ⟨w,tail,done,found⟩ := skip atID candidate
      refine ⟨w,?_,done,?_⟩
      · simpa [loopTrace,scan,qualifies,ident,idTrace,nextTrace] using pre.append tail
      · simpa [lookup_cons,qualifies,ident] using found

end Libp2p.MuxFind.RISCV64
