import Proofs.PeerFindRISCV64Segment

noncomputable section
namespace Libp2p.PeerFind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open Copy.RISCV64 (Event DataAccess)

open Copy.RISCV64 (Peer applyPeers applyPeers_regs)
open ByteComparison.RISCV64 (Within)
set_option maxRecDepth 6000

variable {l : Layout} {initial s : Machine} {i j : Index}

open VarintLength.RISCV64 (OrdinaryWordWrite patchWord)

structure WriteGrant (l : Layout) (initial : Machine) (a : Address) : Prop where
  within : ∃ r ∈ l.writes, Span r a 8 ∧ ∀ b, r.Contains b → l.p.ordinary (l.p.physical b)
  store : ∀ t, Stable l.p initial t → OrdinaryWordWrite t a (l.p.physical a)
  aligned : a.toNat % 8 = 0
  contiguous : ∀ n < 8, l.p.physical (a + BitVec.ofNat 64 n) = l.p.physical a + BitVec.ofNat 64 n

theorem At.write (h : At l initial i s) {a : Address} (grant : WriteGrant l initial a)
    (value : Address) (access : dataAt s i = [⟨a,8,true⟩])
    (next : sequential l.base i = sitePC l.base j)
    (step : ∀ u, u.regs = s.regs → FetchContext (l.p.view u) u l.base i →
      OrdinaryWordWrite (prepare l.base i u) a (l.p.physical a) →
      fetchedStep l.base i u (storeStep l.base i (l.p.physical a) value u)) :
    Segment l s (storeStep l.base i (l.p.physical a) value s) 1 [writing l.base i a] ∧
      At l initial j (storeStep l.base i (l.p.physical a) value s) := by
  obtain ⟨r,hr,span,ordinary⟩ := grant.within
  refine ⟨h.single ?_ access ?_,h.code,h.frame.store _ _ _ hr span grant.contiguous ordinary,
    (storeStep_pc _ _).trans (congrArg some next)⟩
  · refine ⟨step s rfl h.fetch (grant.store _ (h.frame.stable.stage _ _)),?_⟩
    intro ps safe
    have ctx := h.context.peers ps safe
    have same := applyPeers_regs s ps
    have pc : (applyPeers s ps).regs.get? .PC = some (sitePC l.base i) := by rw [same,h.pc]
    have executed := step _ same (ctx.codeAt h.code.boundary pc) (grant.store _ (ctx.stable.stage _ _))
    have protectedRegion : r ∈ l.protectedData := List.mem_append_right _ hr
    have apart : ∀ w ∈ ps, ∀ n < 8, w.1 ≠ l.p.physical a + BitVec.ofNat 64 n := by
      intro w hw n hn
      rw [← grant.contiguous n hn]
      exact ((safe w hw).data _ protectedRegion _ (span n hn)).symm
    rw [storeStep_peers _ _ _ apart] at executed
    exact executed
  · intro x mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨r,hr,span⟩

theorem At.sd (h : At l initial i s) (src : regidx) (off : BitVec 12)
    {sp a value : Address} (stack : G.x2.get s = some sp)
    (known : ∀ u : Machine, u.regs = s.regs →
      (rX_bits src).run (prepare l.base i u) = .ok value (prepare l.base i u))
    (shape : (siteAt i).scalar = .STORE (off,src,G.x2.idx,8))
    (sum : sp + off.signExtend 64 = a) (grant : WriteGrant l initial a)
    (next : sequential l.base i = sitePC l.base j) :
    Segment l s (storeStep l.base i (l.p.physical a) value s) 1 [writing l.base i a] ∧
      At l initial j (storeStep l.base i (l.p.physical a) value s) := by
  refine h.write grant value ?_ next fun u same code wr =>
    code.sd src off ((G.x2.same same).trans stack) (known u same) shape sum wr grant.aligned
  have effective : sp + sign_extend (m := 64) off = a := sum
  simp only [dataAt,shape,G.x2.read stack,effective]
  rfl

theorem At.output (h : At l initial 49 s) {a value : Address}
    (pointer : G.x21.get s = some a) (known : G.x10.get s = some value)
    (grant : WriteGrant l initial a) (next : sequential l.base 49 = sitePC l.base 50) :
    Segment l s (storeStep l.base 49 (l.p.physical a) value s) 1 [writing l.base 49 a] ∧
      At l initial 50 (storeStep l.base 49 (l.p.physical a) value s) := by
  refine h.write grant value ?_ next fun _ same code wr =>
    code.output ((G.x21.same same).trans pointer) ((G.x10.same same).trans known) wr grant.aligned
  have shape : (siteAt 49).scalar = .STORE (0,G.x10.idx,G.x21.idx,8) := rfl
  have zero : sign_extend (m := 64) (0 : BitVec 12) = 0#64 := rfl
  simp only [dataAt,shape,G.x21.read pointer,zero,BitVec.add_zero]
  rfl

theorem WriteGrant.readback {a : Address} (grant : WriteGrant l initial a)
    (value : Address) (idx : Index) (t : Machine) :
    mappedBytes (l.p.view (storeStep l.base idx (l.p.physical a) value t)) a 8 = value :=
  ByteComparison.RISCV64.mapped_saved_word _ (prepare l.base idx t) _ _ grant.contiguous

#print axioms At.sd
#print axioms At.output

end Libp2p.PeerFind.RISCV64
