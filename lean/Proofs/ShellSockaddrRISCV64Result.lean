import Proofs.ShellSockaddrRISCV64Select

namespace Libp2p.ShellSockaddr.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.ShellRoom.RISCV64 (Stable)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3500000

def familySite (v6 : Bool) : Fin 33 := if v6 then 22 else 13
def familyStoreSite (v6 : Bool) : Fin 33 := if v6 then 23 else 14
def portStoreSite (v6 : Bool) : Fin 33 := if v6 then 24 else 15
def addressSite (v6 : Bool) : Fin 33 := if v6 then 25 else 16
def lengthSite (v6 : Bool) : Fin 33 := if v6 then 29 else 18
def lengthStoreSite (v6 : Bool) : Fin 33 := if v6 then 30 else 19
def statusSite (v6 : Bool) : Fin 33 := if v6 then 31 else 20
def returnSite (v6 : Bool) : Fin 33 := if v6 then 32 else 21

theorem fields {p : Placement} {s t : Machine} {base input output length stop : Address} (v6 : Bool)
    (b : Boundary p s base input output length stop) (loaded : ImageMapped (p.view s) base)
    (h : Live p s t base input output length) (pc : t.regs.get? .PC = some (sitePC base (familySite v6)))
    (port : t.regs.get? .x6 = some (swappedPort (addressValue p s input).port)) :
    ∃ u, Live p s u base input output length ∧ u.regs.get? .PC = some (sitePC base (addressSite v6)) ∧
      u.mem = (patchWidth 2 (patchWidth 2 t (p.physical output) (familyPrefix .linux v6))
        (p.physical (output + 2)) (networkPort (addressValue p s input).port)).mem ∧
      Prefix p base input output length stop (List.range' (familySite v6).val 3) t u := by
  let i := familySite v6
  let j := familyStoreSite v6
  let k := portStoreSite v6
  let family := (familyPrefix .linux v6).setWidth 64
  let a := writeAdvanced base i t .x7 family
  have stepA : ClosedSingle p base input output length stop i t a := by
    apply closedImmediate b h i pc .x7 (.Regidx 7) (if v6 then 10 else 2) family (by decide)
    · cases v6 <;> rfl
    · intro m; cases v6 <;> rfl
  have ha := writeLive b h loaded i .x7 family rfl (by decide)
  have pcA := next_written base i j t .x7 family (by cases v6 <;> decide)
  let first := p.physical (output + BitVec.ofNat 64 0)
  let c := stored base j 2 first (familyPrefix .linux v6) a
  have stepC : ClosedSingle p base input output length stop j a c := by
    have eq : family.setWidth 16 = familyPrefix .linux v6 := by cases v6 <;> decide +kernel
    have one := nativeStore b ha j pcA 0 2 (.inl rfl) (by decide) (by decide) rfl (.Regidx 7) family
      (by
        intro m regs; apply readX7; rw [regs]
        simp (disch := decide) only [a, writeAdvanced, finishAt, prepared, read_put, read_put_other])
      (by cases v6 <;> rfl)
    rw [eq] at one
    exact one
  have hc := storeLive b ha loaded j 2 first (familyPrefix .linux v6) (nativeOwned b 0 2 (by decide))
  have pcC := next_store base j k a 2 first (familyPrefix .linux v6) (by cases v6 <;> decide)
  let word := swappedPort (addressValue p s input).port
  let second := p.physical (output + BitVec.ofNat 64 2)
  let u := stored base k 2 second (networkPort (addressValue p s input).port) c
  have stepU : ClosedSingle p base input output length stop k c u := by
    have one := nativeStore b hc k pcC 2 2 (.inl rfl) (by decide) (by decide) rfl (.Regidx 6) word
      (by
        intro m regs; apply readX6; rw [regs]
        simpa (disch := decide) only [c, a, stored, patch_regs, writeAdvanced, finishAt, prepared, read_put_other] using port)
      (by cases v6 <;> rfl)
    rw [swapped_port_low] at one
    exact one
  have hu := storeLive b hc loaded k 2 second (networkPort (addressValue p s input).port) (nativeOwned b 2 2 (by decide))
  have done := next_store base k (addressSite v6) c 2 second (networkPort (addressValue p s input).port)
    (by cases v6 <;> decide)
  refine ⟨u, hu, done, ?_, ?_⟩
  · have memC : c.mem = (patchWidth 2 t first (familyPrefix .linux v6)).mem :=
      patch_mem (prepared base j a) t 2 first (familyPrefix .linux v6) rfl
    have memU := patch_mem (prepared base k c) (patchWidth 2 t first (familyPrefix .linux v6))
      2 second (networkPort (addressValue p s input).port) memC
    simpa [u, stored, first, second] using memU
  · cases v6 <;> exact single_cons h stepA (single_cons ha stepC (single_cons hc stepU Prefix.nil))

private theorem low_read (m : LinuxMapping) (a : Address) :
    (mappedBytes m a 8).setWidth 32 = mappedBytes m a 4 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i fit
  simp only [mappedBytes, BitVec.getLsbD_setWidth, BitVec.getLsbD_append, Nat.sub_sub]
  simp (disch := omega) [fit, show i - 24 < 8 by omega]

theorem copy4 {p : Placement} {s t : Machine} {base input output length stop : Address}
    (b : Boundary p s base input output length stop) (loaded : ImageMapped (p.view s) base)
    (h : Live p s t base input output length) (pc : t.regs.get? .PC = some (sitePC base 16)) :
    ∃ u, Live p s u base input output length ∧ u.regs.get? .PC = some (sitePC base 18) ∧
      u.mem = (patchWidth 4 t (p.physical (output + 4)) ((addressValue p s input).lowIP.setWidth 32)).mem ∧
      Prefix p base input output length stop (List.range' 16 2) t u := by
  let ip := (addressValue p s input).lowIP.setWidth 32
  let a := writeAdvanced base 16 t .x7 (ip.setWidth 64)
  have stepA : ClosedSingle p base input output length stop 16 t a := by
    have one := closedLoad b h 16 pc 16 4 (.inl rfl) (by decide) (by decide) rfl (.Regidx 7) .x7 (by decide) rfl rfl
      (fun _ _ => rfl)
    rw [← low_read] at one
    exact one
  have ha := writeLive b h loaded 16 .x7 (ip.setWidth 64) rfl (by decide)
  have pcA := next_written base 16 17 t .x7 (ip.setWidth 64) (by decide)
  let dest := p.physical (output + BitVec.ofNat 64 4)
  let u := stored base 17 4 dest ip a
  have narrowed : (ip.setWidth 64).setWidth 32 = ip := by
    simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
  have stepU : ClosedSingle p base input output length stop 17 a u := by
    have one := nativeStore b ha 17 pcA 4 4 (.inr (.inl rfl)) (by decide) (by decide) rfl (.Regidx 7) (ip.setWidth 64)
      (by
        intro m regs; apply readX7; rw [regs]
        simp (disch := decide) only [prepared, a, writeAdvanced, finishAt, read_put, read_put_other]) rfl
    rw [narrowed] at one
    exact one
  have hu := storeLive b ha loaded 17 4 dest ip (nativeOwned b 4 4 (by decide))
  refine ⟨u, hu, next_store base 17 18 a 4 dest ip (by decide), ?_,
    single_cons h stepA (single_cons ha stepU Prefix.nil)⟩
  exact patch_mem (prepared base 17 a) t 4 dest ip rfl

theorem copy6 {p : Placement} {s t : Machine} {base input output length stop : Address}
    (b : Boundary p s base input output length stop) (loaded : ImageMapped (p.view s) base)
    (h : Live p s t base input output length) (pc : t.regs.get? .PC = some (sitePC base 25)) :
    ∃ u, Live p s u base input output length ∧ u.regs.get? .PC = some (sitePC base 29) ∧
      u.mem = (patchWidth 8 (patchWidth 8 t (p.physical (output + 8)) (addressValue p s input).lowIP)
        (p.physical (output + 16)) (addressValue p s input).highIP).mem ∧
      Prefix p base input output length stop (List.range' 25 4) t u := by
  let adr := addressValue p s input
  let a := writeAdvanced base 25 t .x7 adr.lowIP
  have stepA : ClosedSingle p base input output length stop 25 t a := by
    have one := closedLoad b h 25 pc 16 8 (.inr rfl) (by decide) (by decide) rfl (.Regidx 7) .x7 (by decide) rfl rfl
      (fun _ _ => rfl)
    simpa [a, adr, addressValue, unsigned_word] using one
  have ha := writeLive b h loaded 25 .x7 adr.lowIP rfl (by decide)
  have pcA := next_written base 25 26 t .x7 adr.lowIP (by decide)
  let c := writeAdvanced base 26 a .x28 adr.highIP
  have stepC : ClosedSingle p base input output length stop 26 a c := by
    have one := closedLoad b ha 26 pcA 24 8 (.inr rfl) (by decide) (by decide) rfl (.Regidx 28) .x28 (by decide) rfl rfl
      (fun _ _ => rfl)
    simpa [c, adr, addressValue, unsigned_word] using one
  have hc := writeLive b ha loaded 26 .x28 adr.highIP rfl (by decide)
  have pcC := next_written base 26 27 a .x28 adr.highIP (by decide)
  let first := p.physical (output + BitVec.ofNat 64 8)
  let d := stored base 27 8 first adr.lowIP c
  have stepD : ClosedSingle p base input output length stop 27 c d := by
    have one := nativeStore b hc 27 pcC 8 8 (.inr (.inr rfl)) (by decide) (by decide) rfl (.Regidx 7) adr.lowIP
      (by
        intro m regs; apply readX7; rw [regs]
        simp (disch := decide) only [prepared, a, c, writeAdvanced, finishAt, read_put, read_put_other]) rfl
    simpa only [BitVec.setWidth_eq] using one
  have hd := storeLive b hc loaded 27 8 first adr.lowIP (nativeOwned b 8 8 (by decide))
  have pcD := next_store base 27 28 c 8 first adr.lowIP (by decide)
  let second := p.physical (output + BitVec.ofNat 64 16)
  let u := stored base 28 8 second adr.highIP d
  have stepU : ClosedSingle p base input output length stop 28 d u := by
    have one := nativeStore b hd 28 pcD 16 8 (.inr (.inr rfl)) (by decide) (by decide) rfl (.Regidx 28) adr.highIP
      (by
        intro m regs; apply readX28; rw [regs]
        simp (disch := decide) only [prepared, c, d, stored, patch_regs, writeAdvanced, finishAt, read_put, read_put_other]) rfl
    simpa only [BitVec.setWidth_eq] using one
  have hu := storeLive b hd loaded 28 8 second adr.highIP (nativeOwned b 16 8 (by decide))
  refine ⟨u, hu, next_store base 28 29 d 8 second adr.highIP (by decide), ?_,
    single_cons h stepA (single_cons ha stepC (single_cons hc stepD (single_cons hd stepU Prefix.nil)))⟩
  have memD : d.mem = (patchWidth 8 t first adr.lowIP).mem := patch_mem (prepared base 27 c) t 8 first adr.lowIP rfl
  exact patch_mem (prepared base 28 d) (patchWidth 8 t first adr.lowIP) 8 second adr.highIP memD

end Libp2p.ShellSockaddr.RISCV64
