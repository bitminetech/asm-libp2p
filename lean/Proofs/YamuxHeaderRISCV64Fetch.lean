import Proofs.YamuxHeaderRISCV64Decode
import Proofs.YamuxHeaderRISCV64Steps
import Proofs.Discv5IPLANRISCV64RAM

namespace Libp2p.YamuxHeader.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Baseline Discv5.RISCV64.LinuxRAM



def Encoding.fetchResult : Encoding → FetchResult
  | .compressed word => .F_RVC word
  | .base word => .F_Base word

def executableExtent : Nat := 98

def ImageMapped (mapping : LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

private def lowBits : Encoding → BitVec 16
  | .compressed bits => bits
  | .base bits => bits.setWidth 16

theorem address_offset (base : Address) (offset delta : Nat) :
    base + BitVec.ofNat 64 offset + BitVec.ofNat 64 delta =
      base + BitVec.ofNat 64 (offset + delta) := by
  rw [BitVec.ofNat_add, BitVec.add_assoc]

theorem region_contains_offset (region : Region) (valid : region.Valid) (i : Nat)
    (inside : i < region.size) : region.Contains (region.base + BitVec.ofNat 64 i) := by
  change region.base.toNat + region.size ≤ 2 ^ 64 at valid
  have atByte : region.base.toNat + i < 2 ^ 64 := by omega
  have offset : i < 2 ^ 64 := by omega
  have address : (region.base + BitVec.ofNat 64 i).toNat = region.base.toNat + i := by
    simp [BitVec.toNat_add, Nat.mod_eq_of_lt offset, Nat.mod_eq_of_lt atByte]
  change region.base.toNat ≤ _ ∧ _ < region.base.toNat + region.size
  rw [address]
  omega

theorem code_span (base : Address) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (offset width : Nat) (bound : offset + width ≤ executableExtent) :
    Span ⟨base, executableExtent⟩ (base + BitVec.ofNat 64 offset) width := by
  intro i inside
  rw [address_offset]
  exact region_contains_offset _ valid _ (show offset + i < executableExtent by omega)

theorem site_bounds {site : Site} (listed : site ∈ sites) :
    site.offset + 4 ≤ executableExtent ∧ site.offset % 2 = 0 ∧
      site.offset + 2 ≤ image.length := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem lower_linked {site : Site} (listed : site ∈ sites) :
    BitVec.append image[site.offset + 1]! image[site.offset]! = lowBits site.encoding := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem upper_linked {site : Site} (listed : site ∈ sites) {word : BitVec 32}
    (baseForm : site.encoding = .base word) :
    site.offset + 4 ≤ image.length ∧
      BitVec.append (BitVec.append image[site.offset + 3]! image[site.offset + 2]!)
        (lowBits site.encoding) = word := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases baseForm <;> decide +kernel

theorem aligned_offset (base : Address) (baseEven : base.toNat % 2 = 0)
    (offset : Nat) (offsetEven : offset % 2 = 0) :
    Sail.BitVec.access (base + BitVec.ofNat 64 offset) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), Nat.add_mod,
    Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), baseEven, offsetEven]

private theorem fetched_width {site : Site} (listed : site ∈ sites) (upper : BitVec 16)
    (word : ∀ bits, site.encoding = .base bits → BitVec.append upper (lowBits site.encoding) = bits) :
    (if isRVC (lowBits site.encoding) then .F_RVC (lowBits site.encoding)
      else .F_Base (BitVec.append upper (lowBits site.encoding))) = site.encoding.fetchResult := by
  cases shape : site.encoding with
  | compressed bits =>
    have kind : isRVC bits = true := by
      simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        cases shape <;> decide +kernel
    simp [Encoding.fetchResult, lowBits, kind]
  | base bits =>
    have kind : isRVC (bits.setWidth 16) = false := by
      simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        cases shape <;> decide +kernel
    have full := word bits shape
    rw [shape] at full
    simp [Encoding.fetchResult, lowBits, kind, lowBits] at full ⊢
    exact full

private theorem fetch_packet {mapping : LinuxMapping} (s : Machine) (address : Address)
    (half : BitVec 16) (atPC : s.regs.get? .PC = some address)
    (aligned : Sail.BitVec.access address 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (word : OrdinaryRead mapping s address 4 (.InstructionFetch ()))
    (low : OrdinaryRead mapping s address 2 (.InstructionFetch ()))
    (upper : OrdinaryRead mapping s (address + 2#64) 2 (.InstructionFetch ()))
    (encodedHalf : mappedBytes mapping address 2 = half) :
    (fetch ()).run s = .ok
      (if isRVC half then .F_RVC half else .F_Base (BitVec.append (mappedBytes mapping (address + 2#64) 2) half)) s := by
  have wordFetch := fetch_bytes_from_RAM address word
  have lowFetch := fetch_bytes_from_RAM address low
  have upperFetch := fetch_bytes_from_RAM address upper
  rw [mappedBytes_four, encodedHalf] at wordFetch
  rw [encodedHalf] at lowFetch
  exact fetch_from_granules s address half (mappedBytes mapping (address + 2#64) 2)
    atPC aligned compressed (fun _ => wordFetch) (fun _ => lowFetch) (fun _ _ => upperFetch)

set_option maxHeartbeats 2000000 in
/-- Construct the exact live Sail fetch from the reviewed bytes and the ordinary
RAM grants. The upper half of a four-byte compressed fetch is not assumed to
contain any particular bits, including when it follows the return instruction. -/
theorem fetch_site {mapping : LinuxMapping} {s : Machine} {base : Address}
    (image : ImageMapped mapping base)
    (baseEven : base.toNat % 2 = 0) (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    {site : Site} (listed : site ∈ sites) (atPC : s.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
    (word : OrdinaryRead mapping s (base + BitVec.ofNat 64 site.offset) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping s (base + BitVec.ofNat 64 site.offset) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping s (base + BitVec.ofNat 64 site.offset + 2#64) 2 (.InstructionFetch ())) :
    (fetch ()).run s = .ok (site.encoding.fetchResult) s := by
  let address := base + BitVec.ofNat 64 site.offset
  let upper := mappedBytes mapping (address + 2#64) 2
  obtain ⟨_, offsetEven, lowBound⟩ := site_bounds listed
  have aligned := aligned_offset base baseEven site.offset offsetEven
  have low : mappedBytes mapping address 2 = lowBits site.encoding := by
    rw [mappedBytes_two]
    change BitVec.append (mapping.byteAt (base + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 1))
      (mapping.byteAt (base + BitVec.ofNat 64 site.offset)) = lowBits site.encoding
    rw [address_offset, image _ (by omega), image _ (by omega)]
    exact lower_linked listed
  have full (bits : BitVec 32) (shape : site.encoding = .base bits) :
      BitVec.append upper (lowBits site.encoding) = bits := by
    obtain ⟨bound, value⟩ := upper_linked listed shape
    unfold upper
    rw [mappedBytes_two]
    change BitVec.append
      (BitVec.append
        (mapping.byteAt (base + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 2 + BitVec.ofNat 64 1))
        (mapping.byteAt (base + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 2)))
      (lowBits site.encoding) = bits
    simp only [address_offset]
    rw [image (site.offset + 3) (by omega), image (site.offset + 2) (by omega)]
    exact value
  have fetched := fetch_packet s address (lowBits site.encoding) atPC aligned compressed
    word lower higher low
  have decoded := fetched_width listed upper full
  change (fetch ()).run s =
    .ok (if isRVC (lowBits site.encoding) then .F_RVC (lowBits site.encoding)
      else .F_Base (BitVec.append upper (lowBits site.encoding))) s at fetched
  rw [decoded] at fetched
  exact fetched


/-- Only the pinned Sail handlers used by the leaf are selected. -/
def executeScalar : instruction → SailM ExecutionResult
  | .ITYPE (imm, rs, dst, op) => execute_ITYPE imm rs dst op
  | .BTYPE (imm, rs2, rs1, op) => execute_BTYPE imm rs2 rs1 op
  | .LOAD (imm, rs, dst, unsigned, width) => execute_LOAD imm rs dst unsigned width
  | .STORE (imm, src, rs, width) => execute_STORE imm src rs width
  | .SHIFTIOP (amount, rs, dst, op) => execute_SHIFTIOP amount rs dst op
  | .JAL (imm, dst) => execute_JAL imm dst
  | .JALR (imm, rs, dst) => execute_JALR imm rs dst
  | _ => pure (.Illegal_Instruction ())

def executeLeaf (i : instruction) : SailM ExecutionResult :=
  match expand i with
  | some (.ExecuteAs scalar) => executeScalar scalar
  | _ => executeScalar i

/-- Retire a decoded instruction, using its original encoded width. -/
def retireDecoded (width : Nat) (i : instruction) : SailM Bool := do
  let pc ← get_arch_pc ()
  set_next_pc (pc + BitVec.ofNat 64 width)
  match ← executeLeaf i with
  | .Retire_Success () =>
    tick_pc ()
    pure true
  | _ => pure false

private theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : Machine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl

private theorem run_map {α β : Type} (f : α → β) (a : SailM α) (m : Machine) :
    ((f <$> a : SailM β).run m) = match a.run m with
    | .ok v m' => .ok (f v) m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Functor.map, EStateM.map]
  cases a m <;> rfl

private theorem run_pure {α : Type} (a : α) (m : Machine) :
    (pure a : SailM α).run m = .ok a m := rfl

private theorem run_read (m : Machine) (r : Register) (v : RegisterType r)
    (h : m.regs.get? r = some v) :
    (LeanRV64D.readReg r).run m = .ok v m := by
  unfold LeanRV64D.readReg PreSail.readReg
  rw [run_bind]
  have hg : (get : SailM Machine).run m = .ok m m := rfl
  rw [hg]
  simp only
  rw [h]
  rfl

theorem execute_scalar_of_site {site : Site} (member : site ∈ sites) :
    executeLeaf site.instr = executeScalar site.scalar := by
  have shape := scalar_at member
  cases kind : site.encoding with
  | compressed word =>
    rw [kind] at shape
    simp only [executeLeaf, shape]
  | base word =>
    simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | contradiction | rfl

private theorem read_put (m : Machine) (r : Register) (v : RegisterType r) :
    (put m r v).regs.get? r = some v := Discv5.RISCV64.LinuxRAM.read_put m r v

private theorem run_tick (s : Machine) (pc : BitVec 64) (known : s.regs.get? .nextPC = some pc) :
    (tick_pc ()).run s = .ok () (put s .PC pc) := by
  simp only [tick_pc, run_bind, run_read _ .nextPC _ known]
  have write : (LeanRV64D.writeReg .PC pc).run s = .ok () (put s .PC pc) := rfl
  rw [write]
  simp only
  rw [run_read _ .PC _ (read_put s .PC pc)]
  rfl

/-- A decoded site retires with its actual instruction width. -/
theorem retire_site {s updated : Machine} {site : Site} (member : site ∈ sites)
    (current target : BitVec 64) (atPC : s.regs.get? .PC = some current)
    (effect : (executeScalar site.scalar).run
      (put s .nextPC (current + BitVec.ofNat 64 site.encoding.width)) =
        .ok (.Retire_Success ()) updated)
    (atNext : updated.regs.get? .nextPC = some target) :
    (retireDecoded site.encoding.width site.instr).run s = .ok true (put updated .PC target) := by
  have readPC : (get_arch_pc ()).run s = .ok current s := run_read s .PC current atPC
  have next (pc : BitVec 64) : (set_next_pc pc).run s = .ok () (put s .nextPC pc) := rfl
  simp only [retireDecoded, run_bind, readPC, next, execute_scalar_of_site member,
    effect, run_tick _ _ atNext, run_pure]


/-- A sequence of actual Sail fetch, decode and retirement steps. -/
inductive Replay (base : BitVec 64) : Machine → List Site → Machine → Prop
  | done (s : Machine) : Replay base s [] s
  | next {before after final : Machine} {tail : List Site} (site : Site)
      (inImage : site ∈ sites) (atPC : before.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
      (fetched : (LeanRV64D.Functions.fetch ()).run before = .ok site.encoding.fetchResult before)
      (decoded : site.encoding.decode.run before = .ok site.instr before)
      (retired : (retireDecoded site.encoding.width site.instr).run before = .ok true after)
      (rest : Replay base after tail final) : Replay base before (site :: tail) final

/-- A mapped fetch and successful scalar handler constitute one Sail replay step. -/
theorem fetched_step {mapping : LinuxMapping} {before written : Machine} {base : Address}
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0)
    (compressed : (currentlyEnabled .Ext_Zca).run before = .ok true before)
    (landing : (currentlyEnabled .Ext_Zicfilp).run before = .ok false before)
    {site : Site} (listed : site ∈ sites)
    (atPC : before.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
    (word : OrdinaryRead mapping before (base + BitVec.ofNat 64 site.offset) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping before (base + BitVec.ofNat 64 site.offset) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping before (base + BitVec.ofNat 64 site.offset + 2#64) 2 (.InstructionFetch ()))
    (handler : (executeScalar site.scalar).run
      (put before .nextPC (base + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 site.encoding.width)) =
        .ok (.Retire_Success ()) written)
    (target : Address) (next : written.regs.get? .nextPC = some target) :
    Replay base before [site] (put written .PC target) := by
  refine .next site listed atPC (fetch_site image even compressed listed atPC word lower higher)
    (decoded_with_extensions before compressed landing listed) ?_ (.done _)
  exact retire_site listed _ _ atPC handler next

def siteAt (index : Fin 25) : Site := sites[index.val]'(by exact index.isLt)
def sitePC (base : BitVec 64) (index : Fin 25) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset
def sequentialTarget (base : BitVec 64) (index : Fin 25) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width
def prepared (base : BitVec 64) (index : Fin 25) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)
def writeAdvanced (base : BitVec 64) (index : Fin 25) (s : Machine)
    (register : Register) (value : RegisterType register) : Machine :=
  put (put (prepared base index s) register value) .PC (sequentialTarget base index)

/-- A scalar register write advances one fetched site. -/
theorem write_step {mapping : LinuxMapping} {before : Machine} {base : Address}
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0)
    (compressed : (currentlyEnabled .Ext_Zca).run before = .ok true before)
    (landing : (currentlyEnabled .Ext_Zicfilp).run before = .ok false before)
    (index : Fin 25) (atPC : before.regs.get? .PC = some (sitePC base index))
    (word : OrdinaryRead mapping before (sitePC base index) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping before (sitePC base index) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping before (sitePC base index + 2#64) 2 (.InstructionFetch ()))
    (register : Register) (value : RegisterType register) (notPC : .nextPC ≠ register)
    (handler : (executeScalar (siteAt index).scalar).run (prepared base index before) =
      .ok (.Retire_Success ()) (put (prepared base index before) register value)) :
    Replay base before [siteAt index] (writeAdvanced base index before register value) := by
  have member : siteAt index ∈ sites := List.getElem_mem index.isLt
  have next : (put (prepared base index before) register value).regs.get? .nextPC =
      some (sequentialTarget base index) := by
    change (Discv5.RISCV64.LinuxRAM.put (prepared base index before) register value).regs.get? .nextPC = _
    rw [read_put_other _ _ _ _ notPC]
    exact read_put before .nextPC _
  exact fetched_step image even compressed landing member atPC word lower higher handler _ next

/-- The compressed zero initializer is fetched and retired from mapped code. -/
theorem zero_fetched {mapping : LinuxMapping} {s : Machine} {base : Address}
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (atPC : s.regs.get? .PC = some (sitePC base 23))
    (word : OrdinaryRead mapping s (sitePC base 23) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping s (sitePC base 23) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping s (sitePC base 23 + 2#64) 2 (.InstructionFetch ())) :
    Replay base s [siteAt 23] (writeAdvanced base 23 s .x10 0#64) := by
  apply write_step image even compressed landing 23 atPC word lower higher .x10 0#64 (by decide)
  exact execute_zero (prepared base 23 s)

theorem shift_fetched_6 {mapping : LinuxMapping} {s : Machine} {base : Address} (value : BitVec 64)
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (atPC : s.regs.get? .PC = some (sitePC base 6)) (known : s.regs.get? .x6 = some value)
    (word : OrdinaryRead mapping s (sitePC base 6) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping s (sitePC base 6) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping s (sitePC base 6 + 2#64) 2 (.InstructionFetch ())) :
    Replay base s [siteAt 6] (writeAdvanced base 6 s .x29 (value >>> 8)) := by
  apply write_step image even compressed landing 6 atPC word lower higher .x29 (value >>> 8) (by decide)
  apply execute_shift_6_8
  change (Discv5.RISCV64.LinuxRAM.put s .nextPC (sequentialTarget base 6)).regs.get? .x6 = _
  rw [read_put_other _ _ _ _ (by decide)]
  exact known

theorem shift_fetched_9 {mapping : LinuxMapping} {s : Machine} {base : Address} (value : BitVec 64)
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (atPC : s.regs.get? .PC = some (sitePC base 9)) (known : s.regs.get? .x7 = some value)
    (word : OrdinaryRead mapping s (sitePC base 9) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping s (sitePC base 9) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping s (sitePC base 9 + 2#64) 2 (.InstructionFetch ())) :
    Replay base s [siteAt 9] (writeAdvanced base 9 s .x29 (value >>> 24)) := by
  apply write_step image even compressed landing 9 atPC word lower higher .x29 (value >>> 24) (by decide)
  apply execute_shift_7_24
  change (Discv5.RISCV64.LinuxRAM.put s .nextPC (sequentialTarget base 9)).regs.get? .x7 = _
  rw [read_put_other _ _ _ _ (by decide)]
  exact known

theorem shift_fetched_11 {mapping : LinuxMapping} {s : Machine} {base : Address} (value : BitVec 64)
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (atPC : s.regs.get? .PC = some (sitePC base 11)) (known : s.regs.get? .x7 = some value)
    (word : OrdinaryRead mapping s (sitePC base 11) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping s (sitePC base 11) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping s (sitePC base 11 + 2#64) 2 (.InstructionFetch ())) :
    Replay base s [siteAt 11] (writeAdvanced base 11 s .x29 (value >>> 16)) := by
  apply write_step image even compressed landing 11 atPC word lower higher .x29 (value >>> 16) (by decide)
  apply execute_shift_7_16
  change (Discv5.RISCV64.LinuxRAM.put s .nextPC (sequentialTarget base 11)).regs.get? .x7 = _
  rw [read_put_other _ _ _ _ (by decide)]
  exact known

theorem shift_fetched_13 {mapping : LinuxMapping} {s : Machine} {base : Address} (value : BitVec 64)
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (atPC : s.regs.get? .PC = some (sitePC base 13)) (known : s.regs.get? .x7 = some value)
    (word : OrdinaryRead mapping s (sitePC base 13) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping s (sitePC base 13) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping s (sitePC base 13 + 2#64) 2 (.InstructionFetch ())) :
    Replay base s [siteAt 13] (writeAdvanced base 13 s .x29 (value >>> 8)) := by
  apply write_step image even compressed landing 13 atPC word lower higher .x29 (value >>> 8) (by decide)
  apply execute_shift_7_8
  change (Discv5.RISCV64.LinuxRAM.put s .nextPC (sequentialTarget base 13)).regs.get? .x7 = _
  rw [read_put_other _ _ _ _ (by decide)]
  exact known

theorem shift_fetched_16 {mapping : LinuxMapping} {s : Machine} {base : Address} (value : BitVec 64)
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (atPC : s.regs.get? .PC = some (sitePC base 16)) (known : s.regs.get? .x28 = some value)
    (word : OrdinaryRead mapping s (sitePC base 16) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping s (sitePC base 16) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping s (sitePC base 16 + 2#64) 2 (.InstructionFetch ())) :
    Replay base s [siteAt 16] (writeAdvanced base 16 s .x29 (value >>> 24)) := by
  apply write_step image even compressed landing 16 atPC word lower higher .x29 (value >>> 24) (by decide)
  apply execute_shift_28_24
  change (Discv5.RISCV64.LinuxRAM.put s .nextPC (sequentialTarget base 16)).regs.get? .x28 = _
  rw [read_put_other _ _ _ _ (by decide)]
  exact known

theorem shift_fetched_18 {mapping : LinuxMapping} {s : Machine} {base : Address} (value : BitVec 64)
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (atPC : s.regs.get? .PC = some (sitePC base 18)) (known : s.regs.get? .x28 = some value)
    (word : OrdinaryRead mapping s (sitePC base 18) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping s (sitePC base 18) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping s (sitePC base 18 + 2#64) 2 (.InstructionFetch ())) :
    Replay base s [siteAt 18] (writeAdvanced base 18 s .x29 (value >>> 16)) := by
  apply write_step image even compressed landing 18 atPC word lower higher .x29 (value >>> 16) (by decide)
  apply execute_shift_28_16
  change (Discv5.RISCV64.LinuxRAM.put s .nextPC (sequentialTarget base 18)).regs.get? .x28 = _
  rw [read_put_other _ _ _ _ (by decide)]
  exact known

theorem shift_fetched_20 {mapping : LinuxMapping} {s : Machine} {base : Address} (value : BitVec 64)
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (atPC : s.regs.get? .PC = some (sitePC base 20)) (known : s.regs.get? .x28 = some value)
    (word : OrdinaryRead mapping s (sitePC base 20) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping s (sitePC base 20) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping s (sitePC base 20 + 2#64) 2 (.InstructionFetch ())) :
    Replay base s [siteAt 20] (writeAdvanced base 20 s .x29 (value >>> 8)) := by
  apply write_step image even compressed landing 20 atPC word lower higher .x29 (value >>> 8) (by decide)
  apply execute_shift_28_8
  change (Discv5.RISCV64.LinuxRAM.put s .nextPC (sequentialTarget base 20)).regs.get? .x28 = _
  rw [read_put_other _ _ _ _ (by decide)]
  exact known

theorem load_fetched_0 {mapping : LinuxMapping} {s : Machine} {base : Address} (value : BitVec 64)
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (atPC : s.regs.get? .PC = some (sitePC base 0))
    (word : OrdinaryRead mapping s (sitePC base 0) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping s (sitePC base 0) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping s (sitePC base 0 + 2#64) 2 (.InstructionFetch ()))
    (read : (vmem_read (.Regidx 10) 0#64 8 (.Load .Data) false false false).run (prepared base 0 s) =
      .ok (.Ok value) (prepared base 0 s)) :
    Replay base s [siteAt 0] (writeAdvanced base 0 s .x5 value) := by
  apply write_step image even compressed landing 0 atPC word lower higher .x5 value (by decide)
  exact execute_load_10 (prepared base 0 s) value read

theorem load_fetched_1 {mapping : LinuxMapping} {s : Machine} {base : Address} (value : BitVec 64)
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (atPC : s.regs.get? .PC = some (sitePC base 1))
    (word : OrdinaryRead mapping s (sitePC base 1) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping s (sitePC base 1) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping s (sitePC base 1 + 2#64) 2 (.InstructionFetch ()))
    (read : (vmem_read (.Regidx 11) 0#64 8 (.Load .Data) false false false).run (prepared base 1 s) =
      .ok (.Ok value) (prepared base 1 s)) :
    Replay base s [siteAt 1] (writeAdvanced base 1 s .x6 value) := by
  apply write_step image even compressed landing 1 atPC word lower higher .x6 value (by decide)
  exact execute_load_11 (prepared base 1 s) value read

theorem load_fetched_2 {mapping : LinuxMapping} {s : Machine} {base : Address} (value : BitVec 64)
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (atPC : s.regs.get? .PC = some (sitePC base 2))
    (word : OrdinaryRead mapping s (sitePC base 2) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping s (sitePC base 2) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping s (sitePC base 2 + 2#64) 2 (.InstructionFetch ()))
    (read : (vmem_read (.Regidx 12) 0#64 8 (.Load .Data) false false false).run (prepared base 2 s) =
      .ok (.Ok value) (prepared base 2 s)) :
    Replay base s [siteAt 2] (writeAdvanced base 2 s .x7 value) := by
  apply write_step image even compressed landing 2 atPC word lower higher .x7 value (by decide)
  exact execute_load_12 (prepared base 2 s) value read

theorem load_fetched_3 {mapping : LinuxMapping} {s : Machine} {base : Address} (value : BitVec 64)
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (atPC : s.regs.get? .PC = some (sitePC base 3))
    (word : OrdinaryRead mapping s (sitePC base 3) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping s (sitePC base 3) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping s (sitePC base 3 + 2#64) 2 (.InstructionFetch ()))
    (read : (vmem_read (.Regidx 13) 0#64 8 (.Load .Data) false false false).run (prepared base 3 s) =
      .ok (.Ok value) (prepared base 3 s)) :
    Replay base s [siteAt 3] (writeAdvanced base 3 s .x28 value) := by
  apply write_step image even compressed landing 3 atPC word lower higher .x28 value (by decide)
  exact execute_load_13 (prepared base 3 s) value read

theorem store_fetched_4 {mapping : LinuxMapping} {s written : Machine} {base : Address}
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (atPC : s.regs.get? .PC = some (sitePC base 4))
    (word : OrdinaryRead mapping s (sitePC base 4) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping s (sitePC base 4) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping s (sitePC base 4 + 2#64) 2 (.InstructionFetch ()))
    (write : (vmem_write (.Regidx 14) 0#64 1 (0#8) (.Store .Data) false false false).run (prepared base 4 s) =
      .ok (.Ok true) written)
    (next : written.regs.get? .nextPC = some (sequentialTarget base 4)) :
    Replay base s [siteAt 4] (put written .PC (sequentialTarget base 4)) := by
  apply fetched_step image even compressed landing (show siteAt 4 ∈ sites from List.getElem_mem (by decide)) atPC word lower higher
  · exact execute_store_byte_0 (prepared base 4 s) written write
  · exact next

theorem store_fetched_5 {mapping : LinuxMapping} {s written : Machine} {base : Address} (value : BitVec 64)
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (atPC : s.regs.get? .PC = some (sitePC base 5))
    (word : OrdinaryRead mapping s (sitePC base 5) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping s (sitePC base 5) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping s (sitePC base 5 + 2#64) 2 (.InstructionFetch ()))
    (known : (prepared base 5 s).regs.get? .x5 = some value)
    (write : (vmem_write (.Regidx 14) 1#64 1 (value.truncate 8) (.Store .Data) false false false).run (prepared base 5 s) =
      .ok (.Ok true) written)
    (next : written.regs.get? .nextPC = some (sequentialTarget base 5)) :
    Replay base s [siteAt 5] (put written .PC (sequentialTarget base 5)) := by
  apply fetched_step image even compressed landing (show siteAt 5 ∈ sites from List.getElem_mem (by decide)) atPC word lower higher
  · exact execute_store_byte_1 (prepared base 5 s) written value known write
  · exact next

theorem store_fetched_7 {mapping : LinuxMapping} {s written : Machine} {base : Address} (value : BitVec 64)
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (atPC : s.regs.get? .PC = some (sitePC base 7))
    (word : OrdinaryRead mapping s (sitePC base 7) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping s (sitePC base 7) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping s (sitePC base 7 + 2#64) 2 (.InstructionFetch ()))
    (known : (prepared base 7 s).regs.get? .x29 = some value)
    (write : (vmem_write (.Regidx 14) 2#64 1 (value.truncate 8) (.Store .Data) false false false).run (prepared base 7 s) =
      .ok (.Ok true) written)
    (next : written.regs.get? .nextPC = some (sequentialTarget base 7)) :
    Replay base s [siteAt 7] (put written .PC (sequentialTarget base 7)) := by
  apply fetched_step image even compressed landing (show siteAt 7 ∈ sites from List.getElem_mem (by decide)) atPC word lower higher
  · exact execute_store_byte_2 (prepared base 7 s) written value known write
  · exact next

theorem store_fetched_8 {mapping : LinuxMapping} {s written : Machine} {base : Address} (value : BitVec 64)
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (atPC : s.regs.get? .PC = some (sitePC base 8))
    (word : OrdinaryRead mapping s (sitePC base 8) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping s (sitePC base 8) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping s (sitePC base 8 + 2#64) 2 (.InstructionFetch ()))
    (known : (prepared base 8 s).regs.get? .x6 = some value)
    (write : (vmem_write (.Regidx 14) 3#64 1 (value.truncate 8) (.Store .Data) false false false).run (prepared base 8 s) =
      .ok (.Ok true) written)
    (next : written.regs.get? .nextPC = some (sequentialTarget base 8)) :
    Replay base s [siteAt 8] (put written .PC (sequentialTarget base 8)) := by
  apply fetched_step image even compressed landing (show siteAt 8 ∈ sites from List.getElem_mem (by decide)) atPC word lower higher
  · exact execute_store_byte_3 (prepared base 8 s) written value known write
  · exact next

theorem store_fetched_10 {mapping : LinuxMapping} {s written : Machine} {base : Address} (value : BitVec 64)
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (atPC : s.regs.get? .PC = some (sitePC base 10))
    (word : OrdinaryRead mapping s (sitePC base 10) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping s (sitePC base 10) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping s (sitePC base 10 + 2#64) 2 (.InstructionFetch ()))
    (known : (prepared base 10 s).regs.get? .x29 = some value)
    (write : (vmem_write (.Regidx 14) 4#64 1 (value.truncate 8) (.Store .Data) false false false).run (prepared base 10 s) =
      .ok (.Ok true) written)
    (next : written.regs.get? .nextPC = some (sequentialTarget base 10)) :
    Replay base s [siteAt 10] (put written .PC (sequentialTarget base 10)) := by
  apply fetched_step image even compressed landing (show siteAt 10 ∈ sites from List.getElem_mem (by decide)) atPC word lower higher
  · exact execute_store_byte_4 (prepared base 10 s) written value known write
  · exact next

theorem store_fetched_12 {mapping : LinuxMapping} {s written : Machine} {base : Address} (value : BitVec 64)
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (atPC : s.regs.get? .PC = some (sitePC base 12))
    (word : OrdinaryRead mapping s (sitePC base 12) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping s (sitePC base 12) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping s (sitePC base 12 + 2#64) 2 (.InstructionFetch ()))
    (known : (prepared base 12 s).regs.get? .x29 = some value)
    (write : (vmem_write (.Regidx 14) 5#64 1 (value.truncate 8) (.Store .Data) false false false).run (prepared base 12 s) =
      .ok (.Ok true) written)
    (next : written.regs.get? .nextPC = some (sequentialTarget base 12)) :
    Replay base s [siteAt 12] (put written .PC (sequentialTarget base 12)) := by
  apply fetched_step image even compressed landing (show siteAt 12 ∈ sites from List.getElem_mem (by decide)) atPC word lower higher
  · exact execute_store_byte_5 (prepared base 12 s) written value known write
  · exact next

theorem store_fetched_14 {mapping : LinuxMapping} {s written : Machine} {base : Address} (value : BitVec 64)
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (atPC : s.regs.get? .PC = some (sitePC base 14))
    (word : OrdinaryRead mapping s (sitePC base 14) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping s (sitePC base 14) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping s (sitePC base 14 + 2#64) 2 (.InstructionFetch ()))
    (known : (prepared base 14 s).regs.get? .x29 = some value)
    (write : (vmem_write (.Regidx 14) 6#64 1 (value.truncate 8) (.Store .Data) false false false).run (prepared base 14 s) =
      .ok (.Ok true) written)
    (next : written.regs.get? .nextPC = some (sequentialTarget base 14)) :
    Replay base s [siteAt 14] (put written .PC (sequentialTarget base 14)) := by
  apply fetched_step image even compressed landing (show siteAt 14 ∈ sites from List.getElem_mem (by decide)) atPC word lower higher
  · exact execute_store_byte_6 (prepared base 14 s) written value known write
  · exact next

theorem store_fetched_15 {mapping : LinuxMapping} {s written : Machine} {base : Address} (value : BitVec 64)
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (atPC : s.regs.get? .PC = some (sitePC base 15))
    (word : OrdinaryRead mapping s (sitePC base 15) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping s (sitePC base 15) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping s (sitePC base 15 + 2#64) 2 (.InstructionFetch ()))
    (known : (prepared base 15 s).regs.get? .x7 = some value)
    (write : (vmem_write (.Regidx 14) 7#64 1 (value.truncate 8) (.Store .Data) false false false).run (prepared base 15 s) =
      .ok (.Ok true) written)
    (next : written.regs.get? .nextPC = some (sequentialTarget base 15)) :
    Replay base s [siteAt 15] (put written .PC (sequentialTarget base 15)) := by
  apply fetched_step image even compressed landing (show siteAt 15 ∈ sites from List.getElem_mem (by decide)) atPC word lower higher
  · exact execute_store_byte_7 (prepared base 15 s) written value known write
  · exact next

theorem store_fetched_17 {mapping : LinuxMapping} {s written : Machine} {base : Address} (value : BitVec 64)
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (atPC : s.regs.get? .PC = some (sitePC base 17))
    (word : OrdinaryRead mapping s (sitePC base 17) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping s (sitePC base 17) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping s (sitePC base 17 + 2#64) 2 (.InstructionFetch ()))
    (known : (prepared base 17 s).regs.get? .x29 = some value)
    (write : (vmem_write (.Regidx 14) 8#64 1 (value.truncate 8) (.Store .Data) false false false).run (prepared base 17 s) =
      .ok (.Ok true) written)
    (next : written.regs.get? .nextPC = some (sequentialTarget base 17)) :
    Replay base s [siteAt 17] (put written .PC (sequentialTarget base 17)) := by
  apply fetched_step image even compressed landing (show siteAt 17 ∈ sites from List.getElem_mem (by decide)) atPC word lower higher
  · exact execute_store_byte_8 (prepared base 17 s) written value known write
  · exact next

theorem store_fetched_19 {mapping : LinuxMapping} {s written : Machine} {base : Address} (value : BitVec 64)
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (atPC : s.regs.get? .PC = some (sitePC base 19))
    (word : OrdinaryRead mapping s (sitePC base 19) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping s (sitePC base 19) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping s (sitePC base 19 + 2#64) 2 (.InstructionFetch ()))
    (known : (prepared base 19 s).regs.get? .x29 = some value)
    (write : (vmem_write (.Regidx 14) 9#64 1 (value.truncate 8) (.Store .Data) false false false).run (prepared base 19 s) =
      .ok (.Ok true) written)
    (next : written.regs.get? .nextPC = some (sequentialTarget base 19)) :
    Replay base s [siteAt 19] (put written .PC (sequentialTarget base 19)) := by
  apply fetched_step image even compressed landing (show siteAt 19 ∈ sites from List.getElem_mem (by decide)) atPC word lower higher
  · exact execute_store_byte_9 (prepared base 19 s) written value known write
  · exact next

theorem store_fetched_21 {mapping : LinuxMapping} {s written : Machine} {base : Address} (value : BitVec 64)
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (atPC : s.regs.get? .PC = some (sitePC base 21))
    (word : OrdinaryRead mapping s (sitePC base 21) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping s (sitePC base 21) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping s (sitePC base 21 + 2#64) 2 (.InstructionFetch ()))
    (known : (prepared base 21 s).regs.get? .x29 = some value)
    (write : (vmem_write (.Regidx 14) 10#64 1 (value.truncate 8) (.Store .Data) false false false).run (prepared base 21 s) =
      .ok (.Ok true) written)
    (next : written.regs.get? .nextPC = some (sequentialTarget base 21)) :
    Replay base s [siteAt 21] (put written .PC (sequentialTarget base 21)) := by
  apply fetched_step image even compressed landing (show siteAt 21 ∈ sites from List.getElem_mem (by decide)) atPC word lower higher
  · exact execute_store_byte_10 (prepared base 21 s) written value known write
  · exact next

theorem store_fetched_22 {mapping : LinuxMapping} {s written : Machine} {base : Address} (value : BitVec 64)
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (atPC : s.regs.get? .PC = some (sitePC base 22))
    (word : OrdinaryRead mapping s (sitePC base 22) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping s (sitePC base 22) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping s (sitePC base 22 + 2#64) 2 (.InstructionFetch ()))
    (known : (prepared base 22 s).regs.get? .x28 = some value)
    (write : (vmem_write (.Regidx 14) 11#64 1 (value.truncate 8) (.Store .Data) false false false).run (prepared base 22 s) =
      .ok (.Ok true) written)
    (next : written.regs.get? .nextPC = some (sequentialTarget base 22)) :
    Replay base s [siteAt 22] (put written .PC (sequentialTarget base 22)) := by
  apply fetched_step image even compressed landing (show siteAt 22 ∈ sites from List.getElem_mem (by decide)) atPC word lower higher
  · exact execute_store_byte_11 (prepared base 22 s) written value known write
  · exact next

theorem return_fetched {mapping : LinuxMapping} {s : Machine} {base : Address} (target : Address)
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0)
    (profile : DecodeProfile s) (preparedProfile : DecodeProfile (prepared base 24 s))
    (atPC : s.regs.get? .PC = some (sitePC base 24)) (link : s.regs.get? .x1 = some target)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (word : OrdinaryRead mapping s (sitePC base 24) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping s (sitePC base 24) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping s (sitePC base 24 + 2#64) 2 (.InstructionFetch ())) :
    let written := put (prepared base 24 s) .nextPC target
    Replay base s [siteAt 24] (put written .PC target) := by
  let q := prepared base 24 s
  have linkQ : q.regs.get? .x1 = some target := by
    change (Discv5.RISCV64.LinuxRAM.put s .nextPC (sequentialTarget base 24)).regs.get? .x1 = _
    rw [read_put_other _ _ _ _ (by decide)]
    exact link
  have nextQ : q.regs.get? .nextPC = some (sequentialTarget base 24) := read_put s .nextPC _
  have handler := execute_return q target (sequentialTarget base 24) linkQ nextQ aligned
    preparedProfile.compressed preparedProfile.noLandingPads
  have member : siteAt 24 ∈ sites := List.getElem_mem (by decide)
  have next := read_put q .nextPC target
  apply fetched_step image even profile.compressed profile.noLandingPads member atPC word lower higher ?_ _ next
  exact handler

theorem Replay.trans {base : Address} {a b c : Machine} {x y : List Site}
    (first : Replay base a x b) (next : Replay base b y c) : Replay base a (x ++ y) c := by
  induction first with
  | done => exact next
  | next site member atPC fetched decoded retired _ ih =>
    exact .next site member atPC fetched decoded retired (ih next)

end Libp2p.YamuxHeader.RISCV64
