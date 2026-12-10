import Models.ObservedRISCV64
import Proofs.VarintPutRISCV64Fetch

namespace Libp2p.Observed.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintPut.RISCV64 (Machine Encoding executeScalar address_offset region_contains_offset aligned_offset Encoding.width)


def imageBytes : List (BitVec 8) := image.map UInt8.toBitVec

def fetchResult : Encoding → FetchResult
  | .compressed word => .F_RVC word
  | .base word => .F_Base word

def executableExtent : Nat := 146

def ImageMapped (mapping : LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < imageBytes.length → mapping.byteAt (base + BitVec.ofNat 64 i) = imageBytes[i]!

private def lowBits : Encoding → BitVec 16
  | .compressed bits => bits
  | .base bits => bits.setWidth 16

theorem code_span (base : Address) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (offset width : Nat) (bound : offset + width ≤ executableExtent) :
    Span ⟨base, executableExtent⟩ (base + BitVec.ofNat 64 offset) width := by
  intro i inside
  rw [address_offset]
  exact region_contains_offset _ valid _ (show offset + i < executableExtent by omega)

set_option maxRecDepth 10000 in
theorem site_bounds {site : Site} (listed : site ∈ sites) :
    site.offset + 4 ≤ executableExtent ∧ site.offset % 2 = 0 ∧
      site.offset + 2 ≤ imageBytes.length := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with 
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 10000 in
private theorem lower_linked {site : Site} (listed : site ∈ sites) :
    BitVec.append imageBytes[site.offset + 1]! imageBytes[site.offset]! = lowBits site.encoding := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with 
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 10000 in
private theorem upper_linked {site : Site} (listed : site ∈ sites) {word : BitVec 32}
    (baseForm : site.encoding = .base word) :
    site.offset + 4 ≤ imageBytes.length ∧
      BitVec.append (BitVec.append imageBytes[site.offset + 3]! imageBytes[site.offset + 2]!)
        (lowBits site.encoding) = word := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with 
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases baseForm <;> decide +kernel

set_option maxRecDepth 10000 in
private theorem fetched_width {site : Site} (listed : site ∈ sites) (upper : BitVec 16)
    (word : ∀ bits, site.encoding = .base bits → BitVec.append upper (lowBits site.encoding) = bits) :
    (if isRVC (lowBits site.encoding) then .F_RVC (lowBits site.encoding)
      else .F_Base (BitVec.append upper (lowBits site.encoding))) = fetchResult site.encoding := by
  cases shape : site.encoding with
  | compressed bits =>
    have kind : isRVC bits = true := by
      simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with 
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        cases shape <;> decide +kernel
    simp [fetchResult, lowBits, kind]
  | base bits =>
    have kind : isRVC (bits.setWidth 16) = false := by
      simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with 
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        cases shape <;> decide +kernel
    have full := word bits shape
    rw [shape] at full
    simp [fetchResult, lowBits, kind, lowBits] at full ⊢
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

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 25000 in
/-- Construct the exact live Sail fetch from the reviewed bytes and the ordinary
RAM grants. The upper half of a four-byte compressed fetch is not assumed to
contain any particular bits, including when it follows the return instruction. -/
theorem fetch_site {mapping : LinuxMapping} {s : Machine} {base : Address}
    (imageBytes : ImageMapped mapping base)
    (baseEven : base.toNat % 2 = 0) (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    {site : Site} (listed : site ∈ sites) (atPC : s.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
    (word : OrdinaryRead mapping s (base + BitVec.ofNat 64 site.offset) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping s (base + BitVec.ofNat 64 site.offset) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping s (base + BitVec.ofNat 64 site.offset + 2#64) 2 (.InstructionFetch ())) :
    (fetch ()).run s = .ok (fetchResult site.encoding) s := by
  let address := base + BitVec.ofNat 64 site.offset
  let upper := mappedBytes mapping (address + 2#64) 2
  obtain ⟨_, offsetEven, lowBound⟩ := site_bounds listed
  have aligned := aligned_offset base baseEven site.offset offsetEven
  have low : mappedBytes mapping address 2 = lowBits site.encoding := by
    rw [mappedBytes_two]
    change BitVec.append (mapping.byteAt (base + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 1))
      (mapping.byteAt (base + BitVec.ofNat 64 site.offset)) = lowBits site.encoding
    rw [address_offset, imageBytes _ (by omega), imageBytes _ (by omega)]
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
    rw [imageBytes (site.offset + 3) (by omega), imageBytes (site.offset + 2) (by omega)]
    exact value
  have fetched := fetch_packet s address (lowBits site.encoding) atPC aligned compressed
    word lower higher low
  have decoded := fetched_width listed upper full
  change (fetch ()).run s =
    .ok (if isRVC (lowBits site.encoding) then .F_RVC (lowBits site.encoding)
      else .F_Base (BitVec.append upper (lowBits site.encoding))) s at fetched
  rw [decoded] at fetched
  exact fetched


/-- Retire a scalar instruction using its original fetch width. -/
def retireDecoded (width : Nat) (i : instruction) : SailM Bool := do
  let pc ← get_arch_pc ()
  set_next_pc (pc + BitVec.ofNat 64 width)
  match ← executeScalar (lower i) with
  | .Retire_Success () => tick_pc (); pure true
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

private theorem read_put (m : Machine) (r : Register) (v : RegisterType r) :
    (put m r v).regs.get? r = some v := by simp [put]

private theorem run_tick (s : Machine) (pc : BitVec 64) (known : s.regs.get? .nextPC = some pc) :
    (tick_pc ()).run s = .ok () (put s .PC pc) := by
  simp only [tick_pc, run_bind, run_read _ .nextPC _ known]
  have write : (LeanRV64D.writeReg .PC pc).run s = .ok () (put s .PC pc) := rfl
  rw [write]
  simp only
  rw [run_read _ .PC _ (read_put s .PC pc)]
  rfl

/-- Retirement follows the Sail effect and the instruction's encoded width. -/
theorem retire_site {s updated : Machine} (site : Site)
    (current target : BitVec 64) (atPC : s.regs.get? .PC = some current)
    (effect : (executeScalar (lower site.instr)).run
      (put s .nextPC (current + BitVec.ofNat 64 site.encoding.width)) =
        .ok (.Retire_Success ()) updated)
    (atNext : updated.regs.get? .nextPC = some target) :
    (retireDecoded site.encoding.width site.instr).run s = .ok true (put updated .PC target) := by
  have readPC : (get_arch_pc ()).run s = .ok current s := run_read s .PC current atPC
  have next (pc : BitVec 64) : (set_next_pc pc).run s = .ok () (put s .nextPC pc) := rfl
  simp only [retireDecoded, run_bind, readPC, next, effect, run_tick _ _ atNext, run_pure]

/-- A sequence of actual Sail fetch, decode and retirement steps. -/
inductive Replay (base : BitVec 64) : Machine → List Site → Machine → Prop
  | done (s : Machine) : Replay base s [] s
  | next {before after final : Machine} {tail : List Site} (site : Site)
      (inImage : site ∈ sites) (atPC : before.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
      (fetched : (LeanRV64D.Functions.fetch ()).run before = .ok (fetchResult site.encoding) before)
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
    (handler : (executeScalar (Libp2p.Observed.RISCV64.lower site.instr)).run
      (put before .nextPC (base + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 site.encoding.width)) =
        .ok (.Retire_Success ()) written)
    (target : Address) (next : written.regs.get? .nextPC = some target) :
    Replay base before [site] (put written .PC target) := by
  refine .next site listed atPC (fetch_site image even compressed listed atPC word lower higher)
    (decoded_site before compressed landing listed) ?_ (.done _)
  exact retire_site site _ _ atPC handler next

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
theorem byte_vmem_from_RAM {mapping : LinuxMapping} {s : RAMMachine} {address : Address}
    (status : BitVec 64) (mode : SATPMode)
    (atStatus : s.regs.get? .mstatus = some status) (mp : _get_Mstatus_MPRV status = 0#1)
    (user : s.regs.get? .cur_privilege = some .User)
    (translateMode : (translationMode .User).run s = .ok mode s)
    (ram : OrdinaryRead mapping s address 1 (.Load .Data)) :
    (vmem_read_addr (.Virtaddr address) 1 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes mapping address 1)) s := by
  obtain ⟨physical, addr, read⟩ := ram.mapped
  have permission : (translate_and_read_value (.Virtaddr address) 1 (.Load .Data) false false false).run s =
      .ok (.Ok (.Physaddr physical, mappedBytes mapping address 1)) s := by
    simp [translate_and_read_value, addr, read]
  have effective : (effectivePrivilege (.Load .Data) status .User).run s = .ok .User s := by
    simp [effectivePrivilege, mp]
  have stepPage := Libp2p.VarintPut.RISCV64.byte_single_page s address
  have align := Libp2p.VarintPut.RISCV64.byte_aligned address
  have hStatus := run_read s .mstatus status atStatus
  have hUser := run_read s .cur_privilege .User user
  simp only [EStateM.run] at permission effective stepPage hStatus hUser translateMode
  simp [vmem_read_addr, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
    ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, align, stepPage, hStatus, hUser, effective, translateMode, permission,
    Functions.not, sys_misaligned_order_decreasing, bits_of_virtaddr, zeros,
    Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', BitVec.zeroExtend]


/-- Ordinary Linux RAM grants produce a single-byte Sail load. -/
theorem input_vmem_byte_from_RAM {mapping : LinuxMapping} {s : Machine} {address : Address}
    (src : regidx) (base imm : Address)
    (status : BitVec 64) (mode : SATPMode)
    (atStatus : s.regs.get? .mstatus = some status) (mp : _get_Mstatus_MPRV status = 0#1)
    (user : s.regs.get? .cur_privilege = some .User)
    (translateMode : (translationMode .User).run s = .ok mode s)
    (ram : OrdinaryRead mapping s address 1 (.Load .Data))
    (reads : (rX_bits src).run s = .ok base s) (pointer : base + imm = address)
    (unmasked : (transform_effective_address (.Virtaddr address) (.Load .Data)).run s = .ok (.Virtaddr address) s) :
    (vmem_read src imm 1 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes mapping address 1)) s := by
  have source : (get_transformed_data_addr src imm (.Load .Data) 1).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr address)) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, reads,
      pointer, unmasked]
  have mappedRead := byte_vmem_from_RAM status mode atStatus mp user translateMode ram
  simp only [EStateM.run] at source mappedRead
  simp [vmem_read, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, source, mappedRead]

/-- Ordinary Linux RAM grants produce a aligned word Sail load. -/
theorem input_vmem_word_from_RAM {mapping : LinuxMapping} {s : Machine} {address : Address}
    (src : regidx) (base imm : Address)
    (status : BitVec 64) (mode : SATPMode)
    (atStatus : s.regs.get? .mstatus = some status) (mp : _get_Mstatus_MPRV status = 0#1)
    (user : s.regs.get? .cur_privilege = some .User)
    (translateMode : (translationMode .User).run s = .ok mode s)
    (ram : OrdinaryRead mapping s address 8 (.Load .Data)) (aligned : address.toNat % 8 = 0)
    (reads : (rX_bits src).run s = .ok base s) (pointer : base + imm = address)
    (unmasked : (transform_effective_address (.Virtaddr address) (.Load .Data)).run s = .ok (.Virtaddr address) s) :
    (vmem_read src imm 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes mapping address 8)) s := by
  have source : (get_transformed_data_addr src imm (.Load .Data) 8).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr address)) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, reads,
      pointer, unmasked]
  have mappedRead := Discv5.IPLAN.RISCV64.word_vmem_from_RAM status mode atStatus mp user translateMode ram aligned
  simp only [EStateM.run] at source mappedRead
  simp [vmem_read, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, source, mappedRead]

theorem execute_read_selector (s : Machine) (byte : BitVec 64)
    (read : (vmem_read (.Regidx 11) 0#64 8 (.Load .Data) false false false).run s =
      .ok (.Ok byte) s) :
    (execute_LOAD 0 (.Regidx 11) (.Regidx 17) false 8).run s =
      .ok (.Retire_Success ()) (put s .x17 (byte)) := by
  have granted : (vmem_read (.Regidx 11) (sign_extend (m := 64) (0 : BitVec 12))
      8 (.Load .Data) false false false).run s = .ok (.Ok byte) s := read
  have asserted : ((LeanRV64D.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, asserted, granted]
  have extension : extend_value false byte = byte := by
    change byte.signExtend 64 = byte
    simp
  rw [extension]
  rfl

theorem execute_read_family (s : Machine) (byte : BitVec 64)
    (read : (vmem_read (.Regidx 11) 0#64 8 (.Load .Data) false false false).run s =
      .ok (.Ok byte) s) :
    (execute_LOAD 0 (.Regidx 11) (.Regidx 13) false 8).run s =
      .ok (.Retire_Success ()) (put s .x13 (byte)) := by
  have granted : (vmem_read (.Regidx 11) (sign_extend (m := 64) (0 : BitVec 12))
      8 (.Load .Data) false false false).run s = .ok (.Ok byte) s := read
  have asserted : ((LeanRV64D.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, asserted, granted]
  have extension : extend_value false byte = byte := by
    change byte.signExtend 64 = byte
    simp
  rw [extension]
  rfl

theorem execute_read_port (s : Machine) (byte : BitVec 64)
    (read : (vmem_read (.Regidx 11) 8#64 8 (.Load .Data) false false false).run s =
      .ok (.Ok byte) s) :
    (execute_LOAD 8 (.Regidx 11) (.Regidx 14) false 8).run s =
      .ok (.Retire_Success ()) (put s .x14 (byte)) := by
  have granted : (vmem_read (.Regidx 11) (sign_extend (m := 64) (8 : BitVec 12))
      8 (.Load .Data) false false false).run s = .ok (.Ok byte) s := read
  have asserted : ((LeanRV64D.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, asserted, granted]
  have extension : extend_value false byte = byte := by
    change byte.signExtend 64 = byte
    simp
  rw [extension]
  rfl

theorem execute_read_octet (s : Machine) (byte : BitVec 8)
    (read : (vmem_read (.Regidx 13) 0#64 1 (.Load .Data) false false false).run s =
      .ok (.Ok byte) s) :
    (execute_LOAD 0 (.Regidx 13) (.Regidx 14) true 1).run s =
      .ok (.Retire_Success ()) (put s .x14 (byte.zeroExtend 64)) := by
  have granted : (vmem_read (.Regidx 13) (sign_extend (m := 64) (0 : BitVec 12))
      1 (.Load .Data) false false false).run s = .ok (.Ok byte) s := read
  have asserted : ((LeanRV64D.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, asserted, granted]
  have extension : extend_value true byte = byte.zeroExtend 64 := by
    rfl
  rw [extension]
  rfl

/-- A base pointer, offset and ordinary RAM grant produce one Sail byte write. -/
theorem output_byte_vmem_from_RAM {s : Machine} {base offset address physical : Address} {byte : BitVec 8}
    (ram : Libp2p.VarintPut.RISCV64.OrdinaryByteWrite s address physical)
    (read : (rX_bits (.Regidx 12#5)).run s = .ok base s) (effective : base + offset = address) :
    (vmem_write (.Regidx 12#5) offset 1 byte (.Store .Data) false false false).run s =
      .ok (.Ok true) (Libp2p.VarintPut.RISCV64.patchByte s physical byte) := by
  have unmasked := ram.unmasked
  have writes := Libp2p.VarintPut.RISCV64.virtualByteWrite ram byte
  simp only [EStateM.run] at read unmasked writes
  simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, read, effective, unmasked, writes,
    SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
    ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]

/-- Output-word grants cover a fixed displacement from the output pointer. -/
theorem output_vmem_offset_from_RAM {s : Machine} {base physical : Address} (offset : BitVec 12)
    (ram : Libp2p.VarintPut.RISCV64.OrdinaryWordWrite s (base + sign_extend (m := 64) offset) physical)
    (aligned : (base + sign_extend (m := 64) offset).toNat % 8 = 0)
    (pointer : s.regs.get? .x10 = some base) (word : Address) :
    (vmem_write (.Regidx 10#5) (sign_extend (m := 64) offset) 8 word (.Store .Data) false false false).run s =
      .ok (.Ok true) (Libp2p.VarintPut.RISCV64.patchWord s physical word) := by
  have read : (rX_bits (.Regidx 10#5)).run s = .ok base s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x10 base pointer]
  have unmasked := ram.unmasked
  have writes := Libp2p.VarintPut.RISCV64.virtualWordWrite ram aligned word
  simp only [EStateM.run] at read unmasked writes
  simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, read, unmasked, writes,
    SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
    ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]

/-- A granted eight-byte store writes the length selected by x12. -/
theorem execute_store_length (s after : Machine) (word : BitVec 64)
    (known : s.regs.get? .x12 = some word)
    (write : (vmem_write (.Regidx 10) 0#64 8 word (.Store .Data) false false false).run s =
      .ok (.Ok true) after) :
    (execute_STORE 0 (.Regidx 12) (.Regidx 10) 8).run s =
      .ok (.Retire_Success ()) after := by
  have read : (rX_bits (.Regidx 12)).run s = .ok word s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x12 word known]
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb word ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = word := by
    change (word.extractLsb' 0 64).setWidth 64 = word
    rw [BitVec.setWidth_eq, BitVec.extractLsb'_eq_self]
  simp only [execute_STORE, run_bind, run_pure, width, read]
  erw [low, write]
  rfl


/-- A granted byte write stores the low eight bits of the selected register. -/
theorem execute_store_byte (s after : Machine) (src : regidx) (word : BitVec 64)
    (offset : BitVec 12) (read : (rX_bits src).run s = .ok word s)
    (write : (vmem_write (.Regidx 12) (sign_extend (m := 64) offset) 1 (word.truncate 8) (.Store .Data) false false false).run s =
      .ok (.Ok true) after) :
    (execute_STORE offset src (.Regidx 12) 1).run s = .ok (.Retire_Success ()) after := by
  have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb word ((Int.ofNat (1 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 1) =
      word.truncate 8 := by
    change (word.extractLsb' 0 8).setWidth 8 = word.setWidth 8
    rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
  simp only [execute_STORE, run_bind, run_pure, width, read]
  erw [low, write]
  rfl

/-- Each prologue clear writes one eight-byte zero word at its fixed offset. -/
theorem execute_clear (s after : Machine) (offset : BitVec 12)
    (write : (vmem_write (.Regidx 10) (sign_extend (m := 64) offset) 8 0#64
      (.Store .Data) false false false).run s = .ok (.Ok true) after) :
    (execute_STORE offset (.Regidx 0) (.Regidx 10) 8).run s = .ok (.Retire_Success ()) after := by
  have read : (rX_bits (.Regidx 0)).run s = .ok 0#64 s := rfl
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_STORE, run_bind, run_pure, width, read]
  erw [write]
  rfl

private theorem permit_jump (s : Machine) (target : BitVec 64)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (jump_to target).run s = .ok (.Retire_Success ()) (put s .nextPC target) := by
  have lift_sail {α β : Type} (a : SailM α) :
      (monadLift a : SailME β α) = ExceptT.lift a := rfl
  have next (pc : BitVec 64) : (set_next_pc pc).run s = .ok () (put s .nextPC pc) := rfl
  simp only [jump_to, ext_control_check_pc, aligned, PreSail.assert, SailME.run,
    PreSail.PreSailME.run, liftM, lift_sail, beq_self_eq_true, if_true, ExceptT.run_bind,
    ExceptT.run_pure, ExceptT.run_lift, run_map, run_bind, run_pure, next, compressed,
    LeanRV64D.Functions.not, RETIRE_SUCCESS, Bool.not_true, Bool.and_false, Bool.false_eq_true, if_false]

set_option linter.unusedSimpArgs false in
/-- The unsigned comparison branches to the output when the value is below 128. -/
theorem execute_conditional (s : Machine) (imm : BitVec 13) (src rhs : regidx)
    (left right current target : BitVec 64) (equal : Bool)
    (readSrc : (rX_bits src).run s = .ok left s) (readRhs : (rX_bits rhs).run s = .ok right s)
    (pc : s.regs.get? .PC = some current) (dest : current + sign_extend (m := 64) imm = target)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE imm rhs src (if equal then .BEQ else .BNE)).run s =
      .ok (.Retire_Success ()) (if (left == right) == equal then put s .nextPC target else s) := by
  have jump := permit_jump s target aligned compressed
  cases equal <;> by_cases same : left = right <;>
    simp [execute_BTYPE, run_bind, run_pure, readSrc, readRhs, run_read s .PC current pc, dest,
      same, jump, RETIRE_SUCCESS]

theorem execute_add (s after : Machine) (rs2 rs1 dst : regidx) (x y : BitVec 64)
    (first : (rX_bits rs1).run s = .ok x s) (second : (rX_bits rs2).run s = .ok y s)
    (write : (wX_bits dst (x + y)).run s = .ok () after) :
    (execute_RTYPE rs2 rs1 dst .ADD).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_RTYPE, run_bind, run_pure, first, second, write, RETIRE_SUCCESS]

theorem execute_addi (s after : Machine) (src dst : regidx) (imm : BitVec 12) (x : BitVec 64)
    (read : (rX_bits src).run s = .ok x s)
    (write : (wX_bits dst (x + sign_extend (m := 64) imm)).run s = .ok () after) :
    (execute_ITYPE imm src dst .ADDI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_ITYPE, run_bind, run_pure, read, write, RETIRE_SUCCESS]

theorem execute_sub (s after : Machine) (rs2 rs1 dst : regidx) (x y : BitVec 64)
    (first : (rX_bits rs1).run s = .ok x s) (second : (rX_bits rs2).run s = .ok y s)
    (write : (wX_bits dst (x - y)).run s = .ok () after) :
    (execute_RTYPE rs2 rs1 dst .SUB).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_RTYPE, run_bind, run_pure, first, second, write, RETIRE_SUCCESS]

theorem execute_port_shift (s : Machine) (word : BitVec 64)
    (known : s.regs.get? .x14 = some word) :
    (execute_SHIFTIOP 8 (.Regidx 14) (.Regidx 15) .SRLI).run s =
      .ok (.Retire_Success ()) (put s .x15 (word >>> 8)) := by
  have read : (rX_bits (.Regidx 14)).run s = .ok word s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x14 word known]
  simp only [execute_SHIFTIOP, run_bind, run_pure, read]
  rfl

inductive ArgumentReg where
  | x10
  | x11
  | x12
  | x13
  | x14
  | x15
  | x16
  | x17

def ArgumentReg.index : ArgumentReg → regidx
  | .x10 => .Regidx 10
  | .x11 => .Regidx 11
  | .x12 => .Regidx 12
  | .x13 => .Regidx 13
  | .x14 => .Regidx 14
  | .x15 => .Regidx 15
  | .x16 => .Regidx 16
  | .x17 => .Regidx 17

def ArgumentReg.read (s : Machine) (r : ArgumentReg) : Option (BitVec 64) :=
  match r with
  | .x10 => s.regs.get? .x10
  | .x11 => s.regs.get? .x11
  | .x12 => s.regs.get? .x12
  | .x13 => s.regs.get? .x13
  | .x14 => s.regs.get? .x14
  | .x15 => s.regs.get? .x15
  | .x16 => s.regs.get? .x16
  | .x17 => s.regs.get? .x17

def ArgumentReg.write (s : Machine) (r : ArgumentReg) (value : BitVec 64) : Machine :=
  match r with
  | .x10 => put s .x10 value
  | .x11 => put s .x11 value
  | .x12 => put s .x12 value
  | .x13 => put s .x13 value
  | .x14 => put s .x14 value
  | .x15 => put s .x15 value
  | .x16 => put s .x16 value
  | .x17 => put s .x17 value

theorem read_argument (s : Machine) (r : ArgumentReg) (v : BitVec 64) (known : r.read s = some v) :
    (rX_bits r.index).run s = .ok v s := by
  cases r <;> simp only [ArgumentReg.read] at known
  · simp [ArgumentReg.index, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x10 v known]
  · simp [ArgumentReg.index, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 v known]
  · simp [ArgumentReg.index, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x12 v known]
  · simp [ArgumentReg.index, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x13 v known]
  · simp [ArgumentReg.index, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x14 v known]
  · simp [ArgumentReg.index, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x15 v known]
  · simp [ArgumentReg.index, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x16 v known]
  · simp [ArgumentReg.index, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x17 v known]

theorem write_argument (s : Machine) (r : ArgumentReg) (v : BitVec 64) :
    (wX_bits r.index v).run s = .ok () (r.write s v) := by
  cases r <;> rfl

#print axioms fetched_step
#print axioms input_vmem_byte_from_RAM
#print axioms execute_read_octet
#print axioms output_byte_vmem_from_RAM
#print axioms output_vmem_offset_from_RAM
#print axioms execute_conditional
#print axioms execute_port_shift
#print axioms read_argument
#print axioms write_argument

end Libp2p.Observed.RISCV64
