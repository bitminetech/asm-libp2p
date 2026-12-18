import Proofs.ShellFlushRISCV64Arguments
namespace Libp2p.ShellFlush.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}

theorem readVia {a x : Word} (same : t.mem = v.mem)
    (h : readAt p v a = x) : readAt p t a = x := by
  have all : Same (fun _ => False) v t := fun _ _ => by rw [same]
  exact (all.read (fun _ _ z => z)).trans h

def fields (state : Args) (n : Nat) : Copy.WordJob :=
  ⟨1,0,word state.used,word n,0,word state.used - word n⟩

theorem jobValue (b : Boundary p s base state stop) {n : Nat} (fit : n ≤ state.used) :
    (fields state n).toJob = ShellMove.job state.used n := by
  have hi := b.limit
  simp only [fields,Copy.WordJob.toJob,ShellMove.job,word,BitVec.toNat_ofNat,
    BitVec.toNat_sub_of_le (show word n ≤ word state.used by
      simp only [word,BitVec.le_def,BitVec.toNat_ofNat];omega)]
  congr 1 <;> omega

def moveArgs (p : Placement) (state : Args) (n : Nat) (t : Machine) :=
  let m0 := store p t (state.frame+word 112) (1#64)
  let m1 := store p m0 (state.frame+word 120) (0#64)
  let m2 := store p m1 (state.frame+word 128) (word state.used)
  let m3 := store p m2 (state.frame+word 136) (word n)
  let m4 := store p m3 (state.frame+word 144) (0#64)
  let m5 := store p m4 (state.frame+word 152) (word state.used - word n)
  m5

theorem moveSetup (b : Boundary p s base state stop) (saved : Saved p state stop t)
    {n : Nat} (eq : v.mem = (moveArgs p state n t).mem) :
    Saved p state stop v ∧ Same (Temp p state) t v ∧
    readAt p v (state.frame+word 112) = 1#64 ∧
    readAt p v (state.frame+word 120) = 0#64 ∧
    readAt p v (state.frame+word 128) = word state.used ∧
    readAt p v (state.frame+word 136) = word n ∧
    readAt p v (state.frame+word 144) = 0#64 ∧
    readAt p v (state.frame+word 152) = word state.used - word n := by
  have m : Same (Temp p state) t t := fun _ _ => rfl
  have h0 := Saved.scratchWrite b saved 112 (by decide) (by decide) (by decide) (1#64)
  have m0 := Same.stackWrite b m (1#64) 112 (by decide) (by decide)
  have h1 := Saved.scratchWrite b h0 120 (by decide) (by decide) (by decide) (0#64)
  have m1 := Same.stackWrite b m0 (0#64) 120 (by decide) (by decide)
  have h2 := Saved.scratchWrite b h1 128 (by decide) (by decide) (by decide) (word state.used)
  have m2 := Same.stackWrite b m1 (word state.used) 128 (by decide) (by decide)
  have h3 := Saved.scratchWrite b h2 136 (by decide) (by decide) (by decide) (word n)
  have m3 := Same.stackWrite b m2 (word n) 136 (by decide) (by decide)
  have h4 := Saved.scratchWrite b h3 144 (by decide) (by decide) (by decide) (0#64)
  have m4 := Same.stackWrite b m3 (0#64) 144 (by decide) (by decide)
  have h5 := Saved.scratchWrite b h4 152 (by decide) (by decide) (by decide) (word state.used - word n)
  have m5 := Same.stackWrite b m4 (word state.used - word n) 152 (by decide) (by decide)
  refine ⟨h5.congr eq,m5.congr eq,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · apply readVia eq
    unfold moveArgs readAt
    dsimp only
    rw [otherStack b 152 112 (by decide) (by decide) (by decide) (by decide)]
    rw [otherStack b 144 112 (by decide) (by decide) (by decide) (by decide)]
    rw [otherStack b 136 112 (by decide) (by decide) (by decide) (by decide)]
    rw [otherStack b 128 112 (by decide) (by decide) (by decide) (by decide)]
    rw [otherStack b 120 112 (by decide) (by decide) (by decide) (by decide)]
    exact onStack b _ _ 112 (by decide) (by decide)
  · apply readVia eq
    unfold moveArgs readAt
    dsimp only
    rw [otherStack b 152 120 (by decide) (by decide) (by decide) (by decide)]
    rw [otherStack b 144 120 (by decide) (by decide) (by decide) (by decide)]
    rw [otherStack b 136 120 (by decide) (by decide) (by decide) (by decide)]
    rw [otherStack b 128 120 (by decide) (by decide) (by decide) (by decide)]
    exact onStack b _ _ 120 (by decide) (by decide)
  · apply readVia eq
    unfold moveArgs readAt
    dsimp only
    rw [otherStack b 152 128 (by decide) (by decide) (by decide) (by decide)]
    rw [otherStack b 144 128 (by decide) (by decide) (by decide) (by decide)]
    rw [otherStack b 136 128 (by decide) (by decide) (by decide) (by decide)]
    exact onStack b _ _ 128 (by decide) (by decide)
  · apply readVia eq
    unfold moveArgs readAt
    dsimp only
    rw [otherStack b 152 136 (by decide) (by decide) (by decide) (by decide)]
    rw [otherStack b 144 136 (by decide) (by decide) (by decide) (by decide)]
    exact onStack b _ _ 136 (by decide) (by decide)
  · apply readVia eq
    unfold moveArgs readAt
    dsimp only
    rw [otherStack b 152 144 (by decide) (by decide) (by decide) (by decide)]
    exact onStack b _ _ 144 (by decide) (by decide)
  · apply readVia eq
    unfold moveArgs readAt
    dsimp only
    exact onStack b _ _ 152 (by decide) (by decide)

def notifyArgs (p : Placement) (state : Args) (n : Nat) (t : Machine) :=
  let m0 := store p t (state.frame+word 112) (5#64)
  let m1 := store p m0 (state.frame+word 120) (state.request.handle)
  let m2 := store p m1 (state.frame+word 128) (word n)
  m2

theorem notifySetup (b : Boundary p s base state stop) (saved : Saved p state stop t)
    {n : Nat} (eq : v.mem = (notifyArgs p state n t).mem) :
    Saved p state stop v ∧ Same (Temp p state) t v ∧
    readAt p v (state.frame+word 112) = 5#64 ∧
    readAt p v (state.frame+word 120) = state.request.handle ∧
    readAt p v (state.frame+word 128) = word n := by
  have m : Same (Temp p state) t t := fun _ _ => rfl
  have h0 := Saved.scratchWrite b saved 112 (by decide) (by decide) (by decide) (5#64)
  have m0 := Same.stackWrite b m (5#64) 112 (by decide) (by decide)
  have h1 := Saved.scratchWrite b h0 120 (by decide) (by decide) (by decide) (state.request.handle)
  have m1 := Same.stackWrite b m0 (state.request.handle) 120 (by decide) (by decide)
  have h2 := Saved.scratchWrite b h1 128 (by decide) (by decide) (by decide) (word n)
  have m2 := Same.stackWrite b m1 (word n) 128 (by decide) (by decide)
  refine ⟨h2.congr eq,m2.congr eq,?_ ,?_ ,?_ ⟩
  · apply readVia eq
    unfold notifyArgs readAt
    dsimp only
    rw [otherStack b 128 112 (by decide) (by decide) (by decide) (by decide)]
    rw [otherStack b 120 112 (by decide) (by decide) (by decide) (by decide)]
    exact onStack b _ _ 112 (by decide) (by decide)
  · apply readVia eq
    unfold notifyArgs readAt
    dsimp only
    rw [otherStack b 128 120 (by decide) (by decide) (by decide) (by decide)]
    exact onStack b _ _ 120 (by decide) (by decide)
  · apply readVia eq
    unfold notifyArgs readAt
    dsimp only
    exact onStack b _ _ 128 (by decide) (by decide)

def dropArgs (p : Placement) (state : Args) (e : Nat) (t : Machine) :=
  let m0 := store p t (state.frame+word 112) (word e)
  m0

theorem dropSetup (b : Boundary p s base state stop) (saved : Saved p state stop t)
    {e : Nat} (eq : v.mem = (dropArgs p state e t).mem) :
    Saved p state stop v ∧ Same (Temp p state) t v ∧
    readAt p v (state.frame+word 112) = word e := by
  have m : Same (Temp p state) t t := fun _ _ => rfl
  have h0 := Saved.scratchWrite b saved 112 (by decide) (by decide) (by decide) (word e)
  have m0 := Same.stackWrite b m (word e) 112 (by decide) (by decide)
  refine ⟨h0.congr eq,m0.congr eq,?_ ⟩
  · apply readVia eq
    unfold dropArgs readAt
    dsimp only
    exact onStack b _ _ 112 (by decide) (by decide)


theorem moveJob (b : Boundary p s base state stop) (saved : Saved p state stop t)
    {n : Nat} (eq : v.mem = (moveArgs p state n t).mem) :
    Copy.RISCV64.readCopyJob p v (descriptor state) = fields state n := by
  obtain ⟨_,_,m0,m1,m2,m3,m4,m5⟩ := moveSetup b saved eq
  have ext (x : BitVec 64) : (extend_value false x : BitVec 64) = x := by
    simp [extend_value,sign_extend,Sail.BitVec.signExtend,BitVec.signExtend_eq]
  unfold Copy.RISCV64.readCopyJob fields
  congr 1
  · rw [Copy.RISCV64.descriptorWord,ext]
    change readAt p v (state.frame+112#64+0#64) = _
    rw [BitVec.add_assoc]
    exact m0
  · rw [Copy.RISCV64.descriptorWord,ext]
    change readAt p v (state.frame+112#64+8#64) = _
    rw [BitVec.add_assoc]
    exact m1
  · rw [Copy.RISCV64.descriptorWord,ext]
    change readAt p v (state.frame+112#64+16#64) = _
    rw [BitVec.add_assoc]
    exact m2
  · rw [Copy.RISCV64.descriptorWord,ext]
    change readAt p v (state.frame+112#64+24#64) = _
    rw [BitVec.add_assoc]
    exact m3
  · rw [Copy.RISCV64.descriptorWord,ext]
    change readAt p v (state.frame+112#64+32#64) = _
    rw [BitVec.add_assoc]
    exact m4
  · rw [Copy.RISCV64.descriptorWord,ext]
    change readAt p v (state.frame+112#64+40#64) = _
    rw [BitVec.add_assoc]
    exact m5

end Libp2p.ShellFlush.RISCV64
