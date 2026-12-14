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

open Copy.RISCV64 (UserRAM)

structure ReadGrant (l : Layout) (initial : Machine) (a : Address) (n : Nat) : Prop where
  within : ∃ r ∈ l.reads, Span r a n
  load : ∀ t, Stable l.p initial t → ReadAt (l.p.view t) t a (l.p.physical a) n (.Load .Data)
  mode : ∀ t, Stable l.p initial t → UserRAM t
  unmasked : ∀ t, Stable l.p initial t → (transform_effective_address (.Virtaddr a) (.Load .Data)).run t =
    .ok (.Virtaddr a) t
  aligned : a.toNat % n = 0

theorem ReadGrant.ready {a : Address} {n : Nat} (h : ReadGrant l initial a n)
    (st : Stable l.p initial s) (idx : Index) :
    Readable (l.p.view s) (prepare l.base idx s) a n := by
  have prep := st.stage l.base idx
  exact ⟨h.mode _ prep,(h.load _ prep).ordinary,h.aligned,h.unmasked _ prep⟩

theorem At.read (h : At l initial i s) (d : G)
    {a value : Address} {n : Nat} (grant : ReadGrant l initial a n)
    (extract : BitVec (8 * n) → Address)
    (contents : extract (mappedBytes (l.p.view s) a n) = value)
    (access : dataAt s i = [⟨a,n,false⟩])
    (next : sequential l.base i = sitePC l.base j)
    (step : ∀ u, u.regs = s.regs → FetchContext (l.p.view u) u l.base i →
      Readable (l.p.view u) (prepare l.base i u) a n →
      fetchedStep l.base i u (regStep l.base i d (extract (mappedBytes (l.p.view u) a n)) u)) :
    Segment l s (regStep l.base i d value s) 1 [reading l.base i a n] ∧ At l initial j (regStep l.base i d value s) := by
  refine ⟨h.single ?_ access ?_,h.code,h.frame.reg _ _ _ _,(regStep_pc _ _ _ _ _).trans (congrArg some next)⟩
  · have run := step s rfl h.fetch (grant.ready h.frame.stable i)
    rw [contents] at run
    refine ⟨run,?_⟩
    intro ps safe
    obtain ⟨r,hr,span⟩ := grant.within
    have ctx := h.context.peers ps safe
    have same := applyPeers_regs s ps
    have pc : (applyPeers s ps).regs.get? .PC = some (sitePC l.base i) := by rw [same,h.pc]
    have executed := step _ same (ctx.codeAt h.code.boundary pc) (grant.ready ctx.stable i)
    have protectedRegion : r ∈ l.protectedData := List.mem_append_left _ hr
    rw [safe.load protectedRegion span,contents,regStep_peers] at executed
    exact executed
  · intro x mem
    obtain rfl := List.mem_singleton.mp mem
    exact grant.within

theorem At.ld (h : At l initial i s) (d r : G) (off : BitVec 12)
    {v a value : Address} (known : r.get s = some v) (sum : v + off.signExtend 64 = a)
    (shape : (siteAt i).scalar = .LOAD (off,r.idx,d.idx,false,8))
    (grant : ReadGrant l initial a 8)
    (contents : mappedBytes (l.p.view s) a 8 = value)
    (next : sequential l.base i = sitePC l.base j) :
    Segment l s (regStep l.base i d value s) 1 [reading l.base i a] ∧ At l initial j (regStep l.base i d value s) := by
  refine h.read d grant (fun w => w) contents ?_ next fun _ same code ready =>
    code.ld r d off ((r.same same).trans known) sum shape ready
  have effective : v + sign_extend (m := 64) off = a := sum
  simp only [dataAt,shape,r.read known,effective]
  rfl

theorem At.lwu (h : At l initial 22 s)
    {v a : Address} {tag : BitVec 32} (known : G.x19.get s = some v) (sum : v + 4 = a)
    (grant : ReadGrant l initial a 4) (contents : mappedBytes (l.p.view s) a 4 = tag)
    (next : sequential l.base 22 = sitePC l.base 23) :
    Segment l s (regStep l.base 22 .x5 (tag.setWidth 64) s) 1 [reading l.base 22 a 4] ∧
      At l initial 23 (regStep l.base 22 .x5 (tag.setWidth 64) s) := by
  refine h.read .x5 grant (fun w => w.setWidth 64) (congrArg (BitVec.setWidth 64) contents)
    ?_ next fun _ same code ready => code.lwu ((G.x19.same same).trans known) sum ready
  have shape : (siteAt 22).scalar = .LOAD (4,G.x19.idx,G.x5.idx,true,4) := rfl
  have effective : v + sign_extend (m := 64) (4#12) = a := sum
  simp only [dataAt,shape,G.x19.read known]
  rw [show v + sign_extend (m := 64) (4 : BitVec 12) = a from effective]
  rfl

#print axioms At.lwu
#print axioms At.ld

end Libp2p.PeerFind.RISCV64
