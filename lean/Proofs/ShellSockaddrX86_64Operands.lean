import Proofs.ShellSockaddrX86_64Path

namespace Libp2p.ShellSockaddr.X86_64
open X86
open Libp2p.VarintLength.X86_64 (ambient)

set_option linter.unusedSimpArgs false

def SiteEvent (base : Val) (s : Cpu) (i : Fin 26) : Event :=
  eventAt base s.regs.rdi s.regs.rsi s.regs.rdx s.regs.rsp i.val

def SitePC (base : Val) (i : Fin 26) : Val := base + BitVec.ofNat 64 offsets[i.val]

theorem loadAt {layout : Layout} {base : Val} {s t : Cpu} (entry : Entry layout base s)
    (h : Stable s t) (i : Fin 26) (pc : t.rip = SitePC base i)
    (size : Size) (dst : GPR) (off width : Nat) (scratch : dst ∈ ([.rax, .rcx, .r8] : List GPR))
    (fits : off + size.bytes ≤ 32)
    (instruction : (instructions layout)[i.val]! =
      ⟨.mov size (.reg dst) (fromAddress (BitVec.ofNat 64 off)), width⟩) :
    let u := (t.setReg size dst (s.mem.readSize size (s.regs.rdi + BitVec.ofNat 64 off))).setRip
      (base + BitVec.ofNat 64 (offsets[i.val] + width))
    Stable s u ∧ ObservedStep layout base t u (SiteEvent base s i) := by
  intro u
  refine ⟨(h.setReg _ _ _ scratch).movePC _, ?_⟩
  apply onSite entry h i pc
  rw [instruction, fromAddress, load t size dst .rdi _ width h.running]
  change (t.setReg size dst (t.mem.readSize size (t.regs.rdi + BitVec.ofNat 64 off))).setRip _ = _
  rw [h.input, h.load entry size off fits, afterPC base t _ width pc]

theorem storeAt {layout : Layout} {base : Val} {s t : Cpu} (entry : Entry layout base s)
    (h : Stable s t) (i : Fin 26) (pc : t.rip = SitePC base i) (size : Size)
    (src : GPR) (off width : Nat) (v : Val) (value : Value.trunc size (t.regs.get src) = v)
    (fits : off + size.bytes ≤ 32)
    (instruction : (instructions layout)[i.val]! =
      ⟨.mov size (toAddress (BitVec.ofNat 64 off)) (.reg src), width⟩) :
    let u := ({t with mem := t.mem.writeSize size (s.regs.rsi + BitVec.ofNat 64 off) v}).setRip
      (base + BitVec.ofNat 64 (offsets[i.val] + width))
    Stable s u ∧ ObservedStep layout base t u (SiteEvent base s i) := by
  intro u
  refine ⟨(h.store _ _ _ (fun j fit => .inl (spanWithin _ _ _ _ fits j fit))).movePC _, ?_⟩
  apply onSite entry h i pc
  rw [instruction, toAddress, store t size src .rsi _ width h.running]
  change ({t with mem := t.mem.writeSize size (t.regs.rsi + BitVec.ofNat 64 off) (Value.trunc size (t.regs.get src))}).setRip _ = _
  rw [h.native, value, afterPC base t _ width pc]

theorem storeFamilyAt {layout : Layout} {base : Val} {s t : Cpu} (entry : Entry layout base s)
    (h : Stable s t) (i : Fin 26) (pc : t.rip = SitePC base i) (v6 : Bool)
    (instruction : (instructions layout)[i.val]! =
      ⟨.mov .w (toAddress 0) (.imm ((familyPrefix layout v6).setWidth 64)), 5⟩) :
    let u := ({t with mem := t.mem.writeSize .w s.regs.rsi ((familyPrefix layout v6).setWidth 64)}).setRip
      (base + BitVec.ofNat 64 (offsets[i.val] + 5))
    Stable s u ∧ ObservedStep layout base t u (SiteEvent base s i) := by
  intro u
  refine ⟨(h.store .w _ _ (fun j fit => .inl ⟨⟨j, by change j < 2 at fit; omega⟩, rfl⟩)).movePC _, ?_⟩
  apply onSite entry h i pc
  rw [instruction, toAddress, storeImm t .w _ .rsi _ 5 h.running]
  change ({t with mem := t.mem.writeSize .w (t.regs.rsi + 0) (Value.trunc .w ((familyPrefix layout v6).setWidth 64))}).setRip _ = _
  have value : Value.trunc .w ((familyPrefix layout v6).setWidth 64) = (familyPrefix layout v6).setWidth 64 := by
    cases layout <;> cases v6 <;> decide +kernel
  rw [h.native, show (0 : Val) = 0#64 from rfl, BitVec.add_zero, value, afterPC base t _ 5 pc]

theorem storeLengthAt {layout : Layout} {base : Val} {s t : Cpu} (entry : Entry layout base s)
    (h : Stable s t) (i : Fin 26) (pc : t.rip = SitePC base i) (v6 : Bool)
    (instruction : (instructions layout)[i.val]! =
      ⟨.mov .q toLength (.imm (nativeLength v6)), 7⟩) :
    let u := ({t with mem := t.mem.writeSize .q s.regs.rdx (nativeLength v6)}).setRip
      (base + BitVec.ofNat 64 (offsets[i.val] + 7))
    Stable s u ∧ ObservedStep layout base t u (SiteEvent base s i) := by
  intro u
  refine ⟨(h.store .q _ _ (fun j fit => .inr ⟨⟨j, fit⟩, rfl⟩)).movePC _, ?_⟩
  apply onSite entry h i pc
  rw [instruction, toLength, storeImm t .q _ .rdx _ 7 h.running]
  change ({t with mem := t.mem.writeSize .q (t.regs.rdx + 0) (Value.trunc .q (nativeLength v6))}).setRip _ = _
  rw [h.length, show (0 : Val) = 0#64 from rfl, BitVec.add_zero, Value.trunc_q, afterPC base t _ 7 pc]

end Libp2p.ShellSockaddr.X86_64
