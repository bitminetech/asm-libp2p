import Proofs.ShellAddressRISCV64Finish

namespace Libp2p.ShellAddress.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open ShellSockaddr.RISCV64 (patchWidth patch_mem)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 5500000

theorem writeAddress_mem (p : Placement) (output : Address) (v : ShellSockaddr.AddressValue)
    {s t : Machine} (eq : s.mem = t.mem) :
    (writeAddress p output v s).mem = (writeAddress p output v t).mem := by
  unfold writeAddress
  repeat apply patch_mem
  exact eq

theorem invoke {p : Placement} {s : Machine} {base input output length stop : Address}
    (b : Boundary p s base input output length stop) (image : ImageMapped (p.view s) base) :
    ∃ final, ClosedExecution base stop (PeerSafe p s base input output length stop) s
      (publicTrace base input output length (classify .linux (value p s input length))) final ∧
      Stable p s final ∧ MemoryFrame p output s final ∧
      final.regs.get? .x10 = some (status (reference .linux (value p s input length))) ∧
      final.mem = (referenceState p s input output length).mem := by
  let v := value p s input length
  change ∃ final, ClosedExecution base stop (PeerSafe p s base input output length stop) s
      (publicTrace base input output length (classify .linux v)) final ∧
      Stable p s final ∧ MemoryFrame p output s final ∧
      final.regs.get? .x10 = some (status (reference .linux v)) ∧
      final.mem = (referenceState p s input output length).mem
  have encode_eq (d : ShellSockaddr.AddressValue) :
      encode p s output d = writeAddress p output d s := by
    unfold encode writeAddress
    rw [show output + (0 : Address) = output from BitVec.add_zero output]
  have okMem (d : ShellSockaddr.AddressValue) (h : reference .linux v = some d) :
      referenceState p s input output length = writeAddress p output d s := by
    change (match reference .linux v with | some a => encode p s output a | none => s) = _
    rw [h]
    exact encode_eq d
  have badMem (h : reference .linux v = none) : referenceState p s input output length = s := by
    change (match reference .linux v with | some a => encode p s output a | none => s) = _
    rw [h]
  obtain ⟨t, first, ready, mem⟩ := extents b image
  by_cases e4 : v.extent = 16#32
  · simp [← show v.extent = (value p s input length).extent from rfl, e4] at first ready
    obtain ⟨u, header, uReady, uMem⟩ := header4 b image ready e4
    by_cases good : v.header = 2#16
    · simp [← show v.header = (value p s input length).header from rfl, good] at uReady
      obtain ⟨w, fields, shape, wMem⟩ := ipv4Fields b image uReady e4
      have fit : 4 ≤ nativeExtent p s length := by change 4 ≤ v.extent.toNat; rw [e4]; decide
      obtain ⟨final, tail, stable, frame, ret, result, writes⟩ :=
        commit b image (ipv4Address v v.ipv4) rfl shape fit
      have run := (first.append (header.append (fields.append tail))) [] final (ClosedExecution.done final ret)
      have cls : classify .linux v = .ipv4 := by
        simp [classify, validIPv4, hasIPv4Extent, ShellSockaddr.familyPrefix, ShellSockaddr.nativeFamily, e4, good]
      have decoded : reference .linux v = some (ipv4Address v v.ipv4) := by
        simp [reference, validIPv4, hasIPv4Extent, ShellSockaddr.familyPrefix, ShellSockaddr.nativeFamily, e4, good]
      exact ⟨final, by rw [cls]; exact run, stable, frame,
        by rw [decoded]; exact result,
        by rw [okMem _ decoded]; exact writes.trans (writeAddress_mem _ _ _ (wMem.trans (uMem.trans mem)))⟩
    · simp [← show v.header = (value p s input length).header from rfl, good] at uReady
      obtain ⟨final, tail, stable, frame, ret, result, writes⟩ := finishStatus false b uReady
      have run := (first.append (header.append tail)) [] final (ClosedExecution.done final ret)
      have e6 : v.extent ≠ 28#32 := by rw [e4]; decide
      have cls : classify .linux v = .invalidIPv4 := by
        simp [classify, validIPv4, hasIPv4Extent, ShellSockaddr.familyPrefix, ShellSockaddr.nativeFamily, e4, good]
      have decoded : reference .linux v = none := by
        simp [reference, validIPv4, validIPv6, hasIPv4Extent, hasIPv6Extent,
          ShellSockaddr.familyPrefix, ShellSockaddr.nativeFamily, e4, e6, good]
      exact ⟨final, by rw [cls]; exact run, stable, frame,
        by rw [decoded]; exact result,
        by rw [badMem decoded]; exact writes.trans (uMem.trans mem)⟩
  · by_cases e6 : v.extent = 28#32
    · simp [← show v.extent = (value p s input length).extent from rfl, e4, e6] at first ready
      obtain ⟨u, header, uReady, uMem⟩ := header6 b image ready e6
      by_cases good : v.header = 10#16
      · simp [← show v.header = (value p s input length).header from rfl, good] at uReady
        obtain ⟨w, fields, shape, wMem⟩ := ipv6Fields b image uReady e6
        have fit : 4 ≤ nativeExtent p s length := by change 4 ≤ v.extent.toNat; rw [e6]; decide
        have port : (ipv6Address v).port = portablePort v.port := by
          unfold ipv6Address
          split <;> rfl
        obtain ⟨final, tail, stable, frame, ret, result, writes⟩ :=
          commit b image (ipv6Address v) port shape fit
        have run := (first.append (header.append (fields.append tail))) [] final (ClosedExecution.done final ret)
        have decoded : reference .linux v = some (ipv6Address v) := by
          simp [reference, validIPv4, validIPv6, hasIPv4Extent, hasIPv6Extent,
            ShellSockaddr.familyPrefix, ShellSockaddr.nativeFamily, e4, e6, good]
        refine ⟨final, ?_, stable, frame, by rw [decoded]; exact result, ?_⟩
        · have indices : (path (classify .linux v)) =
              [0,1,2,3,4] ++ [5,6,7] ++ (if v.low != 0 then [8,9,10,25]
                else if v.high.setWidth 32 == 0xffff0000 then [8,9,10,11,12,13,14,15,16,17,22,23,24]
                else [8,9,10,11,12,13,14,15,25]) ++ List.range' 26 12 := by
            unfold classify
            simp [validIPv4, validIPv6, hasIPv4Extent, hasIPv6Extent,
              ShellSockaddr.familyPrefix, ShellSockaddr.nativeFamily, e4, e6, good]
            by_cases lo : v.low = 0#64 <;> by_cases hi : v.high.setWidth 32 = 0xffff0000#32 <;>
              simp [isMapped, lo, hi] <;> rfl
          unfold publicTrace
          rw [indices]
          simpa only [List.map_append, List.append_assoc, List.append_nil] using run
        · rw [okMem _ decoded]; exact writes.trans (writeAddress_mem _ _ _ (wMem.trans (uMem.trans mem)))
      · simp [← show v.header = (value p s input length).header from rfl, good] at uReady
        obtain ⟨final, tail, stable, frame, ret, result, writes⟩ := finishStatus false b uReady
        have run := (first.append (header.append tail)) [] final (ClosedExecution.done final ret)
        have cls : classify .linux v = .invalidIPv6 := by
          simp [classify, validIPv6, hasIPv4Extent, hasIPv6Extent,
            ShellSockaddr.familyPrefix, ShellSockaddr.nativeFamily, e4, e6, good]
        have decoded : reference .linux v = none := by
          simp [reference, validIPv4, validIPv6, hasIPv4Extent, hasIPv6Extent,
            ShellSockaddr.familyPrefix, ShellSockaddr.nativeFamily, e4, e6, good]
        exact ⟨final, by rw [cls]; exact run, stable, frame,
          by rw [decoded]; exact result,
          by rw [badMem decoded]; exact writes.trans (uMem.trans mem)⟩
    · simp [← show v.extent = (value p s input length).extent from rfl, e4, e6] at first ready
      obtain ⟨final, tail, stable, frame, ret, result, writes⟩ := finishStatus false b ready
      have run := (first.append tail) [] final (ClosedExecution.done final ret)
      have cls : classify .linux v = .invalidExtent := by
        simp [classify, hasIPv4Extent, hasIPv6Extent, e4, e6]
      have decoded : reference .linux v = none := by
        simp [reference, validIPv4, validIPv6, hasIPv4Extent, hasIPv6Extent, e4, e6]
      exact ⟨final, by rw [cls]; exact run, stable, frame,
        by rw [decoded]; exact result,
        by rw [badMem decoded]; exact writes.trans mem⟩

end Libp2p.ShellAddress.RISCV64
