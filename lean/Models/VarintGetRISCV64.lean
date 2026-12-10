import Models.RISCV64LinuxRAM
import Models.VarintPutRISCV64
import LeanRV64D.InstsEnd
import LeanRV64D.Fetch

noncomputable section
namespace Libp2p.VarintGet.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := SequentialState RegisterType trivialChoiceSource

inductive Encoding where
  | compressed (word : BitVec 16)
  | base (word : BitVec 32)
  deriving DecidableEq

def Encoding.bytes : Encoding → List UInt8
  | .compressed word => (List.range 2).map (fun i => UInt8.ofBitVec ((word >>> (8 * i)).setWidth 8))
  | .base word => (List.range 4).map (fun i => UInt8.ofBitVec ((word >>> (8 * i)).setWidth 8))

private theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : Machine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl

private theorem run_pure {α : Type} (a : α) (m : Machine) :
    (pure a : SailM α).run m = .ok a m := rfl

private theorem decode_register (word : BitVec 5) (m : Machine) :
    (encdec_reg_backwards word).run m = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) m := rfl

private theorem pause_enabled (m : Machine) : (currentlyEnabled .Ext_Zihintpause).run m = .ok true m := by
  simp only [currentlyEnabled, hartSupports, run_pure]

set_option maxRecDepth 100000 in
def Encoding.decode : Encoding → SailM instruction
  | .compressed word => encdec_compressed_backwards word
  | .base word => encdec_backwards word

structure Site where
  offset : Nat
  encoding : Encoding
  instr : instruction

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

def sites : List Site :=
  [⟨0, .base 0x0085b883, .LOAD (8, r 11, r 17, false, 8)⟩,
   ⟨4, .compressed 0x618c, .C_LD (0, c 3, c 3)⟩,
   ⟨6, .compressed 0x4681, .C_LI (0, r 13)⟩,
   ⟨8, .compressed 0x4701, .C_LI (0, r 14)⟩,
   ⟨10, .compressed 0x4781, .C_LI (0, r 15)⟩,
   ⟨12, .compressed 0x4829, .C_LI (10, r 16)⟩,
   ⟨14, .base 0x04b6f163, .BTYPE (66, r 11, r 13, .BGEU)⟩,
   ⟨18, .base 0x00d502b3, .RTYPE (r 13, r 10, r 5, .ADD)⟩,
   ⟨22, .base 0x0002c283, .LOAD (0, r 5, r 5, true, 1)⟩,
   ⟨26, .compressed 0x0685, .C_ADDI (1, r 13)⟩,
   ⟨28, .base 0x01068d63, .BTYPE (26, r 16, r 13, .BEQ)⟩,
   ⟨32, .base 0x07f2f313, .ITYPE (127, r 5, r 6, .ANDI)⟩,
   ⟨36, .base 0x00e31333, .RTYPE (r 14, r 6, r 6, .SLL)⟩,
   ⟨40, .compressed 0x979a, .C_ADD (r 15, r 6)⟩,
   ⟨42, .compressed 0x071d, .C_ADDI (7, r 14)⟩,
   ⟨44, .base 0x0802f293, .ITYPE (128, r 5, r 5, .ANDI)⟩,
   ⟨48, .base 0xfc029fe3, .BTYPE (-34, r 0, r 5, .BNE)⟩,
   ⟨52, .compressed 0xa005, .C_J (16)⟩,
   ⟨54, .base 0x00028f63, .BTYPE (30, r 0, r 5, .BEQ)⟩,
   ⟨58, .base 0x0fe2f293, .ITYPE (254, r 5, r 5, .ANDI)⟩,
   ⟨62, .base 0x08000313, .ITYPE (128, r 0, r 6, .ADDI)⟩,
   ⟨66, .base 0x00629463, .BTYPE (8, r 6, r 5, .BNE)⟩,
   ⟨70, .base 0x01088563, .BTYPE (10, r 16, r 17, .BEQ)⟩,
   ⟨74, .compressed 0x4781, .C_LI (0, r 15)⟩,
   ⟨76, .compressed 0x56fd, .C_LI (-1, r 13)⟩,
   ⟨78, .compressed 0xa019, .C_J (3)⟩,
   ⟨80, .compressed 0x4781, .C_LI (0, r 15)⟩,
   ⟨82, .compressed 0x4681, .C_LI (0, r 13)⟩,
   ⟨84, .compressed 0xe21c, .C_SD (0, c 4, c 7)⟩,
   ⟨86, .compressed 0xe614, .C_SD (1, c 4, c 5)⟩,
   ⟨88, .compressed 0x4501, .C_LI (0, r 10)⟩,
   ⟨90, .compressed 0x8082, .C_JR (r 1)⟩]

def image : List UInt8 := sites.flatMap fun site => site.encoding.bytes

theorem image_length : image.length = 92 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem decode0 (m : Machine) (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x0085b883).run m = .ok (.LOAD (8, r 11, r 17, false, 8)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, pause_enabled, landingPads, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem decode1 (m : Machine) (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x618c).run m = .ok (.C_LD (0, c 3, c 3)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, compressed, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem decode2 (m : Machine) (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x4681).run m = .ok (.C_LI (0, r 13)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, compressed, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem decode3 (m : Machine) (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x4701).run m = .ok (.C_LI (0, r 14)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, compressed, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem decode4 (m : Machine) (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x4781).run m = .ok (.C_LI (0, r 15)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, compressed, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem decode5 (m : Machine) (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x4829).run m = .ok (.C_LI (10, r 16)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, compressed, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem decode6 (m : Machine) (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x04b6f163).run m = .ok (.BTYPE (66, r 11, r 13, .BGEU)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, pause_enabled, landingPads, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem decode7 (m : Machine) (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x00d502b3).run m = .ok (.RTYPE (r 13, r 10, r 5, .ADD)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, pause_enabled, landingPads, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem decode8 (m : Machine) (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x0002c283).run m = .ok (.LOAD (0, r 5, r 5, true, 1)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, pause_enabled, landingPads, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem decode9 (m : Machine) (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x0685).run m = .ok (.C_ADDI (1, r 13)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, compressed, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem decode10 (m : Machine) (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x01068d63).run m = .ok (.BTYPE (26, r 16, r 13, .BEQ)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, pause_enabled, landingPads, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem decode11 (m : Machine) (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x07f2f313).run m = .ok (.ITYPE (127, r 5, r 6, .ANDI)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, pause_enabled, landingPads, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem decode12 (m : Machine) (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x00e31333).run m = .ok (.RTYPE (r 14, r 6, r 6, .SLL)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, pause_enabled, landingPads, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem decode13 (m : Machine) (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x979a).run m = .ok (.C_ADD (r 15, r 6)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, compressed, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem decode14 (m : Machine) (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x071d).run m = .ok (.C_ADDI (7, r 14)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, compressed, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem decode15 (m : Machine) (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x0802f293).run m = .ok (.ITYPE (128, r 5, r 5, .ANDI)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, pause_enabled, landingPads, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem decode16 (m : Machine) (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0xfc029fe3).run m = .ok (.BTYPE (-34, r 0, r 5, .BNE)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, pause_enabled, landingPads, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem decode17 (m : Machine) (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0xa005).run m = .ok (.C_J (16)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, compressed, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem decode18 (m : Machine) (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x00028f63).run m = .ok (.BTYPE (30, r 0, r 5, .BEQ)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, pause_enabled, landingPads, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem decode19 (m : Machine) (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x0fe2f293).run m = .ok (.ITYPE (254, r 5, r 5, .ANDI)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, pause_enabled, landingPads, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem decode20 (m : Machine) (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x08000313).run m = .ok (.ITYPE (128, r 0, r 6, .ADDI)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, pause_enabled, landingPads, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem decode21 (m : Machine) (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x00629463).run m = .ok (.BTYPE (8, r 6, r 5, .BNE)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, pause_enabled, landingPads, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem decode22 (m : Machine) (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x01088563).run m = .ok (.BTYPE (10, r 16, r 17, .BEQ)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, pause_enabled, landingPads, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem decode23 (m : Machine) (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x4781).run m = .ok (.C_LI (0, r 15)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, compressed, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem decode24 (m : Machine) (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x56fd).run m = .ok (.C_LI (-1, r 13)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, compressed, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem decode25 (m : Machine) (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0xa019).run m = .ok (.C_J (3)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, compressed, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem decode26 (m : Machine) (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x4781).run m = .ok (.C_LI (0, r 15)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, compressed, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem decode27 (m : Machine) (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x4681).run m = .ok (.C_LI (0, r 13)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, compressed, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem decode28 (m : Machine) (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0xe21c).run m = .ok (.C_SD (0, c 4, c 7)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, compressed, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem decode29 (m : Machine) (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0xe614).run m = .ok (.C_SD (1, c 4, c 5)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, compressed, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem decode30 (m : Machine) (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x4501).run m = .ok (.C_LI (0, r 10)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, compressed, ↓reduceIte]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem decode31 (m : Machine) (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x8082).run m = .ok (.C_JR (r 1)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, compressed, ↓reduceIte]
  rfl

theorem decoded_site (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    {site : Site} (member : site ∈ sites) :
    site.encoding.decode.run m = .ok site.instr m := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact decode0 m landingPads
  · exact decode1 m compressed
  · exact decode2 m compressed
  · exact decode3 m compressed
  · exact decode4 m compressed
  · exact decode5 m compressed
  · exact decode6 m landingPads
  · exact decode7 m landingPads
  · exact decode8 m landingPads
  · exact decode9 m compressed
  · exact decode10 m landingPads
  · exact decode11 m landingPads
  · exact decode12 m landingPads
  · exact decode13 m compressed
  · exact decode14 m compressed
  · exact decode15 m landingPads
  · exact decode16 m landingPads
  · exact decode17 m compressed
  · exact decode18 m landingPads
  · exact decode19 m landingPads
  · exact decode20 m landingPads
  · exact decode21 m landingPads
  · exact decode22 m landingPads
  · exact decode23 m compressed
  · exact decode24 m compressed
  · exact decode25 m compressed
  · exact decode26 m compressed
  · exact decode27 m compressed
  · exact decode28 m compressed
  · exact decode29 m compressed
  · exact decode30 m compressed
  · exact decode31 m compressed

abbrev Index := Fin 32

def siteAt (i : Index) : Site := sites[i.val]

theorem siteAt_mem (i : Index) : siteAt i ∈ sites := List.getElem_mem i.isLt

def Encoding.width : Encoding → Nat
  | .compressed _ => 2
  | .base _ => 4

def Encoding.fetchResult : Encoding → FetchResult
  | .compressed word => .F_RVC word
  | .base word => .F_Base word

def lower (inst : instruction) : instruction :=
  match inst with
  | .C_ADD (dest, src) =>
    match execute_C_ADD dest src with
    | .ExecuteAs scalar => scalar
    | _ => inst
  | _ => VarintPut.RISCV64.lower inst

def retireDecoded (width : Nat) (inst : instruction) : SailM Bool := do
  let pc ← get_arch_pc ()
  set_next_pc (pc + BitVec.ofNat 64 width)
  match ← VarintPut.RISCV64.executeScalar (lower inst) with
  | .Retire_Success () => tick_pc (); pure true
  | _ => pure false

def sitePC (base : BitVec 64) (i : Index) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt i).offset

def sequential (base : BitVec 64) (i : Index) : BitVec 64 :=
  sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width

abbrev put := Discv5.RISCV64.LinuxRAM.put

def prepared (base : BitVec 64) (i : Index) (s : Machine) : Machine :=
  put s .nextPC (sequential base i)

def registerStep (base : BitVec 64) (i : Index) (s : Machine)
    (reg : Register) (value : RegisterType reg) : Machine :=
  put (put (prepared base i s) reg value) .PC (sequential base i)

def branchStep (base : BitVec 64) (i : Index) (s : Machine) (target : BitVec 64) : Machine :=
  put (put (prepared base i s) .nextPC target) .PC target

def retireNext (base : BitVec 64) (i : Index) (s : Machine) : Machine :=
  put (prepared base i s) .PC (sequential base i)

end Libp2p.VarintGet.RISCV64
