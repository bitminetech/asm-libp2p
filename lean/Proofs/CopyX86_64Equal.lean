import Proofs.CopyX86_64Bounds

namespace Libp2p.Copy.X86_64

open X86
open Libp2p.VarintPut.X86_64 (Observation StateEq applyStateWrites)

private theorem execution {base : Val} {s : Cpu} {src dst : Nat} (e : Entry base s src dst) :
    ∃ t, Run base (callSites s) s t ∧ Serial base s t ∧
      BeforeReturn base (returnAddress s) (callSites s).length s t ∧ ABI s t ∧ Result s t ∧
      t.mem = outcomeMemory s ∧ (Trace s).map Observation.access = callAccess s := by
  obtain ⟨t, run, first, pc, status, frame, live, memory, access⟩ :=
    invoke e.imageLoaded e.live e.pc e.codePC e.canReturn e.returnOutside
      (fun _ _ _ => payloadRightsFromLayout e.layout
        (fun i h => e.stateMatch.symm ▸ e.codeSeparate i h)
        (fun i h => e.stateMatch.symm ▸ e.stackSeparate i h))
  obtain ⟨events, observed⟩ := run.observe pc e.returnOutside
  have logged : Serial base s t := by
    unfold Serial Trace
    rw [← observed.events]
    exact observed
  obtain ⟨statusEq, shadow⟩ := outcomeReference e.layout
  exact ⟨t, run, logged, first, ⟨pc, live, frame⟩,
    ⟨status.trans (congrArg (BitVec.ofNat 64) statusEq), memory.symm ▸ shadow⟩, memory, access⟩

private theorem capacityRoom (s : Cpu) (room : Capacity (readJob s)) :
    (callPlan s).1 ≠ 1 := by
  let j := readJob s
  have dst : machineRoom j.destinationOffset j.count j.stateExtent = true := by
    rw [machineRoom_exact]
    exact (withinExtent_eq ..).mpr room.1
  have src : machineRoom j.sourceOffset j.count
      (if j.mode = 0 then j.sourceExtent else j.stateExtent) = true := by
    rw [machineRoom_exact]
    exact (withinExtent_eq ..).mpr room.2
  change (wordPlan j _ _).1 ≠ 1
  by_cases separate : j.mode = 0
  · rw [if_pos separate] at src
    simp [wordPlan, dst, separate, src]
  · rw [if_neg separate] at src
    simp only [wordPlan, dst, Bool.not_true, Bool.false_eq_true, if_false, if_neg separate]
    split <;> omega

theorem referenceClaim : ReferenceClaim := by
  intro base s src dst e
  obtain ⟨t, _, serial, _, _, result, mem, _⟩ := execution e
  have codeEq := (outcomeReference e.layout).1
  refine ⟨t, serial, result, ?_, fun enough => codeEq ▸ capacityRoom s enough⟩
  intro fail
  rcases planKinds s with small | invalid | ⟨src, dst, count, success⟩
  · simpa only [outcomeMemory, small] using mem
  · simpa only [outcomeMemory, invalid] using mem
  · exact False.elim (fail (codeEq.symm.trans (congrArg Prod.fst success)))

theorem abiClaim : ABIClaim := by
  intro base s src dst e
  obtain ⟨t, _, serial, _, abi, _⟩ := execution e
  exact ⟨t, serial, abi⟩

private theorem memoryFrame {base : Val} {s t : Cpu} {src dst : Nat} (e : Entry base s src dst)
    (mem : t.mem = outcomeMemory s) :
    ∀ p, ¬Region s.regs.rdx dst p → t.mem.read p = s.mem.read p := by
  intro p outside
  cases planned : (callPlan s).2 with
  | none => rw [mem]; simp only [outcomeMemory, planned]
  | some r =>
    obtain ⟨source, dest, count⟩ := r
    rw [mem]
    simp only [outcomeMemory, planned]
    apply payloadFrame
    intro i hi hit
    exact outside ((payloadRegions e planned).2 p ⟨i, hi, hit⟩)

theorem memoryClaim : MemoryClaim := by
  intro base s src dst e
  obtain ⟨t, _, serial, _, _, _, mem, access⟩ := execution e
  refine ⟨t, serial, ?_, memoryFrame e mem⟩
  rw [access]
  exact fun _ seen => callAccessBounds e seen

theorem terminationClaim : TerminationClaim := by
  intro base s src dst e
  obtain ⟨t, _, serial, before, abi, _⟩ := execution e
  refine ⟨t, serial, before, abi.1, ?_⟩
  unfold Trace
  rw [logEventsLength]
  exact callLength s

private theorem peersShadow {s : Cpu} {initial : Copy.Memory} (hs : Shadow s.mem initial)
    (writes : List Peer) :
    Shadow (applyPeers s writes).mem (applyWrites (peerBytes writes) initial) := by
  induction writes generalizing s initial with
  | nil => exact hs
  | cons w rest ih =>
    apply ih
    intro address bound
    let a := BitVec.ofNat 64 address
    have toNat : a.toNat = address := by simp [a, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
    by_cases same : a = w.1
    · have eq : address = w.1.toNat := (congrArg BitVec.toNat same) |> (toNat ▸ ·)
      simp [byteView, put, eq, ← same]
    · have diff : address ≠ w.1.toNat := fun eq =>
        same (BitVec.eq_of_toNat_eq (toNat.trans eq))
      simp only [byteView, put, if_neg diff]
      rw [Mem.read_write_ne _ _ _ _ same]
      exact hs address bound

theorem concurrencyClaim : ConcurrencyClaim := by
  intro base s src dst e slots number allowed _
  obtain ⟨t, _, serial, _, frame, result, _, _⟩ := execution e
  obtain ⟨u, scheduled, same⟩ := serial.schedule slots number
    (fun w h => (allowed w h).1) (fun w h => (allowed w h).2)
  have shape : u = {t with mem := u.mem} := by
    have unchanged (q : Cpu) (writes : List Peer) (m : Mem) :
        {applyPeers q writes with mem := m} = {q with mem := m} := by
      induction writes generalizing q with
      | nil => rfl
      | cons w rest ih =>
        exact ih {q with mem := q.mem.write w.1 w.2}
    exact same.1.trans (unchanged t slots.flatten u.mem)
  have shadow := peersShadow result.2 slots.flatten
  refine ⟨u, scheduled, ?_, ?_, ?_⟩
  · unfold ABI ABIFrame at frame ⊢
    rw [shape]
    exact frame
  · rw [shape]
    exact result.1
  · intro p bound
    unfold byteView
    rw [same.2]
    exact shadow p bound

private theorem observationsEq (a b : List Observation)
    (fetches : a.map (fun o => (o.pc, o.width)) = b.map (fun o => (o.pc, o.width)))
    (data : a.map Observation.access = b.map Observation.access) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons e rest ih =>
    cases b with
    | nil => simp at fetches
    | cons f tail =>
      obtain ⟨fp, fr⟩ := List.cons.inj fetches
      obtain ⟨dp, dr⟩ := List.cons.inj data
      have first : e = f := by
        cases e
        cases f
        simp only [Prod.mk.injEq] at fp
        simp only [Observation.access, Prod.mk.injEq] at dp
        simp_all
      rw [first, ih tail fr dr]

theorem publicTraceClaim : PublicTraceClaim := by
  intro base s t src dst src' dst' e f job descriptor source state stack
  obtain ⟨a, runA, serialA, _, _, _, _, accessA⟩ := execution e
  obtain ⟨b, runB, serialB, _, _, _, _, accessB⟩ := execution f
  refine ⟨a, b, serialA, serialB, observationsEq _ _ ?_ ?_⟩
  · unfold Trace
    rw [runA.logPC, runB.logPC]
    simp only [callSites, callPlan, job, source, state]
  · rw [accessA, accessB]
    simp only [callAccess, callPlan, job, descriptor, source, state, stack]

theorem disclosureClaim : DisclosureClaim := by
  intro base s src dst e
  obtain ⟨t, _, serial, _, abi, result, _, _⟩ := execution e
  exact ⟨t, serial, result, abi.2.2⟩

theorem effectsClaim : EffectsClaim := by
  intro base s src dst e
  obtain ⟨t, _, serial, _, abi, _, mem, _⟩ := execution e
  exact ⟨t, serial, abi, memoryFrame e mem⟩

theorem equal : Discv5.Baseline.Equal requirements :=
  ⟨referenceClaim, abiClaim, memoryClaim, terminationClaim, concurrencyClaim,
    publicTraceClaim, disclosureClaim, ⟨by decide +kernel, terminationClaim⟩, effectsClaim⟩

end Libp2p.Copy.X86_64
