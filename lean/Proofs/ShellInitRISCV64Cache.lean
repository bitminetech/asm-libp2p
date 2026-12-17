import Proofs.ShellInitRISCV64Memory
namespace Libp2p.ShellInit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}

open ShellLayout (Params valid stride rounded pollOffset entriesOffset)

def cache (p : Placement) (state : Args) (u : Machine) (q : Params) :=
  let m := store p u state.frame (word (required q))
  let m := store p m (state.frame+8) q.capacity
  let m := store p m (state.frame+16) (rounded q)
  let m := store p m (state.frame+24) (stride q)
  let m := store p m (state.frame+32) pollOffset
  store p m (state.frame+40) (entriesOffset q)

def Values (p : Placement) (state : Args) (t : Machine) (q : Params) :=
  mappedBytes (p.view t) state.frame 8 = word (required q) ∧
  mappedBytes (p.view t) (state.frame+8) 8 = q.capacity ∧
  mappedBytes (p.view t) (state.frame+16) 8 = rounded q ∧
  mappedBytes (p.view t) (state.frame+24) 8 = stride q ∧
  mappedBytes (p.view t) (state.frame+32) 8 = pollOffset ∧
  mappedBytes (p.view t) (state.frame+40) 8 = entriesOffset q

theorem cacheFrame (b : Boundary p s base state stop) {q : Params}
    (h : Same (Temp p state) s u) : Same (Temp p state) s (cache p state u q) := by
  unfold cache
  dsimp only
  unfold Temp
  have sl40 := scratch b 40 (by decide) (by decide)
  simp [word] at sl40
  refine Same.write b ?_ sl40 ⟨40,by decide,rfl⟩
  have sl32 := scratch b 32 (by decide) (by decide)
  simp [word] at sl32
  refine Same.write b ?_ sl32 ⟨32,by decide,rfl⟩
  have sl24 := scratch b 24 (by decide) (by decide)
  simp [word] at sl24
  refine Same.write b ?_ sl24 ⟨24,by decide,rfl⟩
  have sl16 := scratch b 16 (by decide) (by decide)
  simp [word] at sl16
  refine Same.write b ?_ sl16 ⟨16,by decide,rfl⟩
  have sl8 := scratch b 8 (by decide) (by decide)
  simp [word] at sl8
  refine Same.write b ?_ sl8 ⟨8,by decide,rfl⟩
  have sl0 := scratch b 0 (by decide) (by decide)
  simp [word] at sl0
  refine Same.write b ?_ sl0 ⟨0,by decide,by simp [word]⟩
  exact h

theorem cacheValues (b : Boundary p s base state stop) (q : Params) (m : Machine) :
    Values p state (cache p state m q) q ∧
    mappedBytes (p.view (cache p state m q)) (state.frame+48) 8 =
      mappedBytes (p.view m) (state.frame+48) 8 ∧
    mappedBytes (p.view (cache p state m q)) (state.frame+56) 8 =
      mappedBytes (p.view m) (state.frame+56) 8 := by
  have read0 (m : Machine) (x : Address) := onStack b m x 0 (by decide) (by decide)
  have o8_0 := otherStack b 8 0 (by decide) (by decide) (by decide) (by decide)
  have o16_0 := otherStack b 16 0 (by decide) (by decide) (by decide) (by decide)
  have o24_0 := otherStack b 24 0 (by decide) (by decide) (by decide) (by decide)
  have o32_0 := otherStack b 32 0 (by decide) (by decide) (by decide) (by decide)
  have o40_0 := otherStack b 40 0 (by decide) (by decide) (by decide) (by decide)
  have read8 (m : Machine) (x : Address) := onStack b m x 8 (by decide) (by decide)
  have o16_8 := otherStack b 16 8 (by decide) (by decide) (by decide) (by decide)
  have o24_8 := otherStack b 24 8 (by decide) (by decide) (by decide) (by decide)
  have o32_8 := otherStack b 32 8 (by decide) (by decide) (by decide) (by decide)
  have o40_8 := otherStack b 40 8 (by decide) (by decide) (by decide) (by decide)
  have read16 (m : Machine) (x : Address) := onStack b m x 16 (by decide) (by decide)
  have o24_16 := otherStack b 24 16 (by decide) (by decide) (by decide) (by decide)
  have o32_16 := otherStack b 32 16 (by decide) (by decide) (by decide) (by decide)
  have o40_16 := otherStack b 40 16 (by decide) (by decide) (by decide) (by decide)
  have read24 (m : Machine) (x : Address) := onStack b m x 24 (by decide) (by decide)
  have o32_24 := otherStack b 32 24 (by decide) (by decide) (by decide) (by decide)
  have o40_24 := otherStack b 40 24 (by decide) (by decide) (by decide) (by decide)
  have read32 (m : Machine) (x : Address) := onStack b m x 32 (by decide) (by decide)
  have o40_32 := otherStack b 40 32 (by decide) (by decide) (by decide) (by decide)
  have read40 (m : Machine) (x : Address) := onStack b m x 40 (by decide) (by decide)
  simp [word] at read0 o8_0 o16_0 o24_0 o32_0 o40_0 read8 o16_8 o24_8 o32_8 o40_8 read16 o24_16 o32_16 o40_16 read24 o32_24 o40_24 read32 o40_32 read40
  have o0_48 := otherStack b 0 48 (by decide) (by decide) (by decide) (by decide)
  have o8_48 := otherStack b 8 48 (by decide) (by decide) (by decide) (by decide)
  have o16_48 := otherStack b 16 48 (by decide) (by decide) (by decide) (by decide)
  have o24_48 := otherStack b 24 48 (by decide) (by decide) (by decide) (by decide)
  have o32_48 := otherStack b 32 48 (by decide) (by decide) (by decide) (by decide)
  have o40_48 := otherStack b 40 48 (by decide) (by decide) (by decide) (by decide)
  simp [word] at o0_48 o8_48 o16_48 o24_48 o32_48 o40_48
  have o0_56 := otherStack b 0 56 (by decide) (by decide) (by decide) (by decide)
  have o8_56 := otherStack b 8 56 (by decide) (by decide) (by decide) (by decide)
  have o16_56 := otherStack b 16 56 (by decide) (by decide) (by decide) (by decide)
  have o24_56 := otherStack b 24 56 (by decide) (by decide) (by decide) (by decide)
  have o32_56 := otherStack b 32 56 (by decide) (by decide) (by decide) (by decide)
  have o40_56 := otherStack b 40 56 (by decide) (by decide) (by decide) (by decide)
  simp [word] at o0_56 o8_56 o16_56 o24_56 o32_56 o40_56
  simp [Values,cache,read0,o8_0,o16_0,o24_0,o32_0,o40_0,read8,o16_8,o24_8,o32_8,o40_8,read16,o24_16,o32_16,o40_16,read24,o32_24,o40_24,read32,o40_32,read40,o0_48,o8_48,o16_48,o24_48,o32_48,o40_48,o0_56,o8_56,o16_56,o24_56,o32_56,o40_56]

theorem savedValues (b : Boundary p s base state stop) (eq : u.mem = (saved p state stop s).mem) :
    mappedBytes (p.view u) (state.frame+48) 8 = state.ctx ∧
    mappedBytes (p.view u) (state.frame+56) 8 = stop := by
  rw [ShellLayout.RISCV64.MemStable.view eq]
  have read48 (m : Machine) (x : Address) := onStack b m x 48 (by decide) (by decide)
  have o56_48 := otherStack b 56 48 (by decide) (by decide) (by decide) (by decide)
  have read56 (m : Machine) (x : Address) := onStack b m x 56 (by decide) (by decide)
  have o48_56 := otherStack b 48 56 (by decide) (by decide) (by decide) (by decide)
  simp [word] at read48 o56_48 read56 o48_56
  simp [saved,read48,o56_48,read56,o48_56]

theorem bufferValues (b : Boundary p s base state stop) {q : Params}
    (h : Values p state t q) (same : Same (Buffer p state) t u) : Values p state u q := by
  have v0 := stackRead b same 0 (by decide)
  have v8 := stackRead b same 8 (by decide)
  have v16 := stackRead b same 16 (by decide)
  have v24 := stackRead b same 24 (by decide)
  have v32 := stackRead b same 32 (by decide)
  have v40 := stackRead b same 40 (by decide)
  simp [word] at v0 v8 v16 v24 v32 v40
  simpa [Values,v0,v8,v16,v24,v32,v40] using h

end Libp2p.ShellInit.RISCV64
