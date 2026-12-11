import Proofs.ShellAddressX86_64Body

namespace Libp2p.ShellAddress.X86_64
open X86
open ShellSockaddr (Layout familyPrefix)

set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

theorem executes {layout : Layout} {base : Val} {s : Cpu} (e : Entry layout base s) :
    ∃ t, Returned s t ∧ t.mem = resultMemory layout s ∧
      t.regs.rax = status (reference layout (value s)) ∧
      Retires layout base (callTrace layout base s) s t := by
  let v := value s
  obtain ⟨a, ha, ma, pca, runA⟩ := validateExtent e
  by_cases extent4 : v.extent = 16
  · have pc4 : a.rip = sitePC layout base 17 := by
      change a.rip = sitePC layout base 17
      simpa [extent4, ← show v = value s from rfl] using pca
    have extentRun : Traverses layout base s [0,1,2] s a := by
      simpa [extent4, ← show v = value s from rfl] using runA
    obtain ⟨b, hb, mb, pcb, runB⟩ := validateHeaderV4 e ha ma pc4
    by_cases headerEq : v.header = familyPrefix layout false
    · have shape : validIPv4 layout v = true := by simp [validIPv4, hasIPv4Extent, extent4, headerEq]
      have hcpc : b.rip = sitePC layout base 20 := by
        simpa [← show v = value s from rfl, headerEq] using pcb
      obtain ⟨c, hc, mc, pcc, cf, cl, ch, runC⟩ := readIPv4 e hb mb hcpc
      obtain ⟨t, ht, mt, rt, runT⟩ := finishSuccess e hc mc pcc (ipv4Address v v.ipv4) cf rfl cl ch
      have ref : reference layout v = some (ipv4Address v v.ipv4) := by simp [reference, shape]
      have kind : classify layout v = .ipv4 := by simp [classify, hasIPv4Extent, extent4, shape]
      refine ⟨t, ht, ?_, ?_, ?_⟩
      · simpa [resultMemory, ← show v = value s from rfl, ref, ipv4Address] using mt
      · simpa [← show v = value s from rfl, ref, status] using rt
      · unfold callTrace
        rw [← show v = value s from rfl, kind]
        exact extentRun.append (runB.append (runC.append runT))
    · have fail : (v.header == familyPrefix layout false) = false := by simpa using headerEq
      have pcb' : b.rip = sitePC layout base 33 := by
        simpa only [← show v = value s from rfl, fail, Bool.false_eq_true, if_false] using pcb
      obtain ⟨t, ht, mt, rt, runT⟩ := finishFailure e hb mb pcb'
      have ev6 : hasIPv6Extent v = false := by simp [hasIPv6Extent, extent4]
      have shape : validIPv4 layout v = false := by simp [validIPv4, fail]
      have ref : reference layout v = none := by simp [reference, shape, validIPv6, ev6]
      have kind : classify layout v = .invalidIPv4 := by simp [classify, hasIPv4Extent, extent4, shape]
      refine ⟨t, ht, ?_, ?_, ?_⟩
      · simpa [resultMemory, ← show v = value s from rfl, ref] using mt
      · simpa [← show v = value s from rfl, ref, status] using rt
      · unfold callTrace
        rw [← show v = value s from rfl, kind]
        exact extentRun.append (runB.append runT)
  · have no4 : (v.extent == 16) = false := by simpa using extent4
    have extentRun : Traverses layout base s [0,1,2,3,4] s a := by
      simpa only [← show v = value s from rfl, no4, Bool.false_eq_true, if_false] using runA
    by_cases extent6 : v.extent = 28
    · have pc6 : a.rip = sitePC layout base 5 := by
        simpa [← show v = value s from rfl, no4, extent6] using pca
      obtain ⟨b, hb, mb, pcb, runB⟩ := validateHeaderV6 e ha ma pc6
      by_cases headerEq : v.header = familyPrefix layout true
      · have shape : validIPv6 layout v = true := by simp [validIPv6, hasIPv6Extent, extent6, headerEq]
        have pcb' : b.rip = sitePC layout base 8 := by
          simpa [← show v = value s from rfl, headerEq] using pcb
        obtain ⟨c, hc, mc, pcc, cf, cl, ch, runC⟩ := readIPv6 e hb mb pcb'
        have port : (ipv6Address v).port = portablePort v.port := by
          unfold ipv6Address
          split <;> rfl
        obtain ⟨t, ht, mt, rt, runT⟩ := finishSuccess e hc mc pcc (ipv6Address v) cf port cl ch
        have v4 : validIPv4 layout v = false := by unfold validIPv4 hasIPv4Extent; rw [no4]; rfl
        have ref : reference layout v = some (ipv6Address v) := by
          rw [reference, v4, shape]; rfl
        refine ⟨t, ht, ?_, ?_, ?_⟩
        · simpa only [resultMemory, ← show v = value s from rfl, ref] using mt
        · simpa [← show v = value s from rfl, ref, status] using rt
        · unfold callTrace
          rw [← show v = value s from rfl]
          have kind : classify layout v = if v.low != 0 then .ipv6Nonzero else
              if isMapped v then .mapped else .ipv6Other := by
            simp [classify, hasIPv4Extent, hasIPv6Extent, no4, extent6, shape]
          rw [kind]
          have all := extentRun.append (runB.append (runC.append runT))
          by_cases low : v.low = 0
          · rw [show (v.low != 0) = false from by simpa using low]
            by_cases mapped : isMapped v = true
            · simpa [ipv6Path, ← show v = value s from rfl, low, mapped, path] using all
            · have no : isMapped v = false := Bool.eq_false_iff.mpr mapped
              simpa [ipv6Path, ← show v = value s from rfl, low, no, path] using all
          · have nz : (v.low != 0) = true := by simpa using low
            change Traverses layout base s (_ ++ (_ ++ (ipv6Path v ++ _))) s t at all
            unfold ipv6Path at all
            rw [nz] at all
            rw [nz]
            exact all
      · have fail : (v.header == familyPrefix layout true) = false := by simpa using headerEq
        have pcb' : b.rip = sitePC layout base 33 := by
          simpa only [← show v = value s from rfl, fail, Bool.false_eq_true, if_false] using pcb
        obtain ⟨t, ht, mt, rt, runT⟩ := finishFailure e hb mb pcb'
        have shape : validIPv6 layout v = false := by simp [validIPv6, fail]
        have v4 : validIPv4 layout v = false := by unfold validIPv4 hasIPv4Extent; rw [no4]; rfl
        have ref : reference layout v = none := by rw [reference, v4, shape]; rfl
        have kind : classify layout v = .invalidIPv6 := by
          simp [classify, hasIPv4Extent, hasIPv6Extent, no4, extent6, shape]
        refine ⟨t, ht, ?_, ?_, ?_⟩
        · simpa [resultMemory, ← show v = value s from rfl, ref] using mt
        · simpa [← show v = value s from rfl, ref, status] using rt
        · unfold callTrace
          rw [← show v = value s from rfl, kind]
          exact extentRun.append (runB.append runT)
    · have no6 : (v.extent == 28) = false := by simpa using extent6
      have pcf : a.rip = sitePC layout base 33 := by
        change a.rip = sitePC layout base (if v.extent == 16 then 17 else if v.extent == 28 then 5 else 33) at pca
        rw [no4, no6] at pca
        exact pca
      obtain ⟨t, ht, mt, rt, runT⟩ := finishFailure e ha ma pcf
      have v4 : validIPv4 layout v = false := by unfold validIPv4 hasIPv4Extent; rw [no4]; rfl
      have v6 : validIPv6 layout v = false := by unfold validIPv6 hasIPv6Extent; rw [no6]; rfl
      have ref : reference layout v = none := by rw [reference, v4, v6]; rfl
      have kind : classify layout v = .invalidExtent := by
        unfold classify hasIPv4Extent hasIPv6Extent
        rw [no4, no6]
        rfl
      refine ⟨t, ht, ?_, ?_, ?_⟩
      · simpa [resultMemory, ← show v = value s from rfl, ref] using mt
      · simpa [← show v = value s from rfl, ref, status] using rt
      · unfold callTrace
        rw [← show v = value s from rfl, kind]
        exact extentRun.append runT

end Libp2p.ShellAddress.X86_64
