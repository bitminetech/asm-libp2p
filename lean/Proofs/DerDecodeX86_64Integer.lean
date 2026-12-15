import Proofs.DerGetX86_64Equal
import Proofs.DerDecodeX86_64Call
import Proofs.DerGetX86_64

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

namespace Libp2p.DerDecode.X86_64
open X86
open Discv5.Baseline (Address)
open Libp2p.DerGet (Access address region callReturn)
open Libp2p.DerContract (Load)

private theorem offsetPC (base pc : Address) : address base (pc - base).toNat = pc := by
  rw [address, BitVec.ofNat_toNat]
  bv_omega

theorem noWrapperFetch {base : Address} {s : Cpu}
    (valid : (region base imageX86_64.length).Valid)
    (outside : ¬ (region base imageX86_64.length).Contains s.rip) :
    fetchWrapper base s = none := by
  have noneFound : table.find? (fun r => r.1 = (s.rip - base).toNat) = none := by
    apply List.find?_eq_none.mpr
    intro row member found
    have bound := (by decide : ∀ r ∈ table, r.1 < imageX86_64.length) row member
    have eq : row.1 = (s.rip - base).toNat := of_decide_eq_true found
    apply outside
    have inside := Libp2p.DerGet.contains_of_index _ valid bound
    rw [eq, offsetPC] at inside
    exact inside
  unfold fetchWrapper
  rw [noneFound]
  rfl

private def wrapperAction (i : Instr) : Bool :=
  match i.op with
  | .bin .cmp .q (.reg _) (.mem _) | .call _ => true
  | _ => false

open Libp2p.DerGet.X86_64 (width encodings offsets decode) in
theorem integerFetch {base : Address} {s : Cpu} {i : Instr}
    (valid : (region base 215).Valid) (fetched : Libp2p.DerGet.X86_64.fetch base s = some i) :
    (region base 215).Contains s.rip ∧
    observe i s = Libp2p.DerGet.X86_64.observe i s := by
  let off := (s.rip - base).toNat
  have mem : off ∈ offsets := by
    by_cases present : off ∈ offsets
    · exact present
    · have zero : width off = 0 := by
        simp only [width, List.idxOf_eq_length present]
        rfl
      change decode ((List.range (width off)).map _) = some i at fetched
      rw [zero] at fetched
      change (none : Option Instr) = some i at fetched
      cases fetched
  have bound := (by decide : ∀ i ∈ offsets, i < 215) off mem
  refine ⟨?_, ?_⟩
  · simpa only [off, offsetPC] using Libp2p.DerGet.contains_of_index _ valid bound
  · let bs := (List.range (width off)).map (fun j => UInt8.ofBitVec (s.mem.read (address s.rip j)))
    change (encodings.find? (fun row => row.1 == bs)).map Prod.snd = some i at fetched
    cases found : encodings.find? (fun row => row.1 == bs) with
    | none => simp [found] at fetched
    | some row =>
      rw [found, Option.map_some] at fetched
      obtain rfl := Option.some.inj fetched
      have action := (by decide : ∀ row ∈ encodings, wrapperAction row.2 = false)
        row (List.mem_of_find?_eq_some found)
      unfold observe
      split <;> simp_all [wrapperAction]

theorem liftInteger {base integer : Address} {s t : Cpu} {es : List Access}
    (baseValid : (region base imageX86_64.length).Valid)
    (integerValid : (region integer 215).Valid)
    (apart : (region base imageX86_64.length).Disjoint (region integer 215))
    (run : Libp2p.DerGet.X86_64.Executes integer es s t) :
    Executes base integer es s t := by
  induction run with
  | stop => exact .stop _
  | next live load _ ih =>
    obtain ⟨inside, obs⟩ := integerFetch integerValid load
    rw [← obs]
    apply Executes.next live _ ih
    rw [fetch, noWrapperFetch baseValid (fun inWrapper => apart _ inWrapper inside)]
    exact load

def integerGuest (g : Invocation) (s : Cpu) : Libp2p.DerGet.X86_64.Guest :=
  ⟨s, ⟨g.extents.input, 8, 32⟩, g.readable, g.writable, g.executable⟩

def IntegerOutput (q : Libp2p.DerGet.Public) (m : Mem) : Prop :=
  match (Libp2p.DerGet.result q).2 with
  | none => True
  | some v => m.readSize .q q.next = BitVec.ofNat 64 v.next ∧
      match v.magnitude with
      | none => True
      | some bytes => Libp2p.DerGet.slice m.read q.magnitude 32 = bytes ∧
          Libp2p.DerGet.CanonicalPrefix ((q.bytes.take q.count).drop q.start) bytes (v.next-q.start)

theorem invokeInteger {os : OS} {l inner : Load os.profile} {g : Invocation} {s : Cpu}
    {site : Nat} (h : Loaded os l g) (linked : Nested l inner site)
    (loaded : Libp2p.DerGet.X86_64.Loaded os inner (integerGuest g s)) :
    let q := Libp2p.DerGet.X86_64.key (os := os) inner s
    ∃ t,
      IntegerRun (os := os) l g site (Libp2p.DerGet.X86_64.traceX86 q) s t ∧
      Executes l.actualEntry (integerActual l) (Libp2p.DerGet.X86_64.traceX86 q) s t ∧
      t.rip = callReturn inner ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8 ∧
      Libp2p.DerGet.X86_64.Frame s t ∧
      t.regs.rax.toNat = (Libp2p.DerGet.plannedResult q).1 ∧
      t.mem = Libp2p.DerGet.X86_64.finalMem q s.mem ∧ IntegerOutput q t.mem ∧
      Libp2p.DerGet.X86_64.ByteFrame (Libp2p.DerGet.Published q) s.mem t.mem := by
  let p := key (os := os) l g.cpu
  let q := Libp2p.DerGet.X86_64.key (os := os) inner s
  obtain ⟨t, witness⟩ := Libp2p.DerGet.X86_64.witness loaded
  have wrapperValid : (region p.entry imageX86_64.length).Valid := h.geometry.valid _ (by simp [p])
  have integerValid : (region p.integerEntry Libp2p.DerGet.X86_64.image.length).Valid :=
    h.geometry.valid _ (by simp [p])
  have target : inner.actualEntry = integerActual l := linked.2.2.2.1
  have execution := witness.run.1
  change Libp2p.DerGet.X86_64.Executes inner.actualEntry (Libp2p.DerGet.X86_64.traceX86 q) s t.cpu at execution
  rw [target] at execution
  have combined := liftInteger wrapperValid integerValid h.geometry.separateCode execution
  have rebased : (Libp2p.DerGet.X86_64.registered os).run inner (integerGuest g s)
      (Libp2p.DerGet.X86_64.traceX86 q) {integerGuest g s with cpu := t.cpu} :=
    witness.run.2.2.2 ▸ witness.run
  have outputs := (Libp2p.DerGet.X86_64.equal.reference os).2.1 _ _ _ _ loaded witness.run
  exact ⟨t.cpu, ⟨inner, linked, loaded, rebased⟩, combined, witness.run.2.1, witness.live,
    witness.stack, witness.frame, witness.status, witness.mem, outputs.1, outputs.2.1⟩

end Libp2p.DerDecode.X86_64
