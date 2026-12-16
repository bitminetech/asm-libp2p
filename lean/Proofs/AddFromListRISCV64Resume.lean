import Proofs.AddFromListRISCV64Called
noncomputable section
namespace Libp2p.AddFromList.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


open SeenFind (AtByte subrange)

theorem submitEq (c : Call) (p : Mapping) (x : Entry) (h : s.mem = t.mem) :
    (submit c p x s).mem = (submit c p x t).mem := by
  unfold submit MeshAdd.RISCV64.result MeshAdd.reference
  apply MeshAdd.RISCV64.graftEq
  unfold MeshAdd.joinMesh MeshAdd.RISCV64.spills
  repeat apply MeshAdd.RISCV64.storeEq
  exact h

theorem resumeRow (e : Boundary c p s) {m : Machine} {a : Word} {xs : List Entry} {x : Entry}
    (saved : Saved c p s m) (member : x ∈ c.q.rows) (args : Arguments c p s t m a x xs)
    (entry : MeshAdd.RISCV64.Boundary (c.inner x) p t) :
    let n := after c p a x xs m
    ∃ u, MeshAdd.RISCV64.Run (c.inner x) p t u ∧ Ready c p s u 19 n ∧ Saved c p s n ∧
      loadWord p n (c.frame+24) = a+4 ∧ loadWord p n (c.frame+32) = word xs.length ∧
      MeshAdd.RISCV64.Safe (c.inner x) := by
  obtain ⟨u,run,hu,pc,sp,_,_,out,foot,safe⟩ := MeshAdd.RISCV64.verified entry
  have stable : Stable p s u :=
    args.stable.trans ⟨hu.registers,hu.tags,hu.effects,hu.cycles,hu.choices,hu.ordinary⟩
  let n := after c p a x xs m
  have eq : u.mem = n.mem := out.trans (submitEq c p x args.mem)
  obtain ⟨st,pos,len⟩ := savedRow e saved a x xs
  have d : Delta p (c.inner x).owned (preparedRow c p a x xs m) n := by
    intro k hk
    rw [← eq,foot k hk,args.mem]
    rfl
  have inc : ∀ z, (c.inner x).owned z → c.owned z := fun _ h => .inr ⟨x,member,h⟩
  have delta := st.delta.chain d inc
  have live : Live c p s u 19 :=
    ⟨stable,keepImage e (delta.same eq) (fun _ h => h),pc⟩
  have keep (i : Nat) (hi : i+8 ≤ 48) : loadWord p n (c.frame+word i) =
      loadWord p (preparedRow c p a x xs m) (c.frame+word i) :=
    Delta.read e d inc (fun _ hy => .inl (framePart (i:=i) e (by omega) hy))
      (fun _ hy h => e.reserved _ (subrange i hi hy) ⟨x,member,h⟩)
  have link := keep 0 (by decide)
  simp [word] at link
  exact ⟨u,run,⟨live,sp,eq⟩,⟨delta,link.trans st.link,(keep 8 (by decide)).trans st.state,
    (keep 16 (by decide)).trans st.request⟩,(keep 24 (by decide)).trans pos,
    (keep 32 (by decide)).trans len,safe⟩

end Libp2p.AddFromList.RISCV64
