import Proofs.OnAppScoreRISCV64Memory

noncomputable section
namespace Libp2p.OnAppScore.RISCV64
set_option maxRecDepth 14000
set_option maxHeartbeats 6200000
open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open MplexHeader.RISCV64 (Outside physicalApart)
open VarintLength.RISCV64 (address_offset region_contains_offset applyPeerWrites applyPeerWrites_regs)
variable [placement : Placement] [peerPlacement : Peer.RISCV64.Placement]

open Slot.RISCV64 (Encoding)

omit placement peerPlacement in
private theorem encoding_eq {x y : Encoding} (same : Slot.RISCV64.Encoding.fetchResult x =
    Slot.RISCV64.Encoding.fetchResult y) : x = y := by
  cases x <;> cases y <;> simp_all [Slot.RISCV64.Encoding.fetchResult]

omit placement in
private theorem peerUnique {c : Peer.RISCV64.Call} {s t u : Machine} {event : Peer.RISCV64.Event}
    (first : Peer.RISCV64.Step c event s t) (second : Peer.RISCV64.Step c event s u) : t = u := by
  cases first with
  | wrapper _ fetched _ =>
    cases second with
    | wrapper _ fetched' _ =>
      exact (EStateM.Result.ok.inj (fetched.2.2.2.symm.trans fetched'.2.2.2)).2
  | leaf _ run =>
    cases second with
    | leaf _ run' =>
      obtain ⟨site, _, _, _, fetch, decode, retired, _⟩ := run.site
      obtain ⟨site', _, _, _, fetch', decode', retired', _⟩ := run'.site
      have same := encoding_eq (EStateM.Result.ok.inj (fetch.symm.trans fetch')).1
      rw [same] at decode retired
      have instr := (EStateM.Result.ok.inj (decode.symm.trans decode')).1
      rw [instr] at retired
      exact (EStateM.Result.ok.inj (retired.symm.trans retired')).2

private theorem Step.unique {c : Call} {p : Mapping} {s a t u : Machine} {event : Event}
    (first : Step c p s event a t) (second : Step c p s event a u) : t = u := by
  cases first with
  | wrapper _ fetched _ =>
    cases second with
    | wrapper _ other _ =>
      exact (EStateM.Result.ok.inj (fetched.2.2.2.symm.trans other.2.2.2)).2
  | inner _ edge =>
    cases second with
    | inner _ other => exact peerUnique edge other

private theorem Retires.unique {c : Call} {p : Mapping} {o s t u : Machine} {events : List Event}
    (first : Retires c p o events s t) (second : Retires c p o events s u) : t = u := by
  induction first generalizing u with
  | done => cases second; rfl
  | step edge _ ih =>
    cases second with
    | step edge' tail' =>
      cases edge.unique edge'
      exact ih tail'

theorem equal : Equal requirements := by
  constructor
  · intro c p s entry
    obtain ⟨final,run,_,_,_,_,result⟩ := execution entry
    exact ⟨final,run.serial,result⟩
  · intro c p s entry
    obtain ⟨final,run,st,pc,link,sp,_⟩ := execution entry
    exact ⟨final,run.serial,pc,link,sp,st.registers⟩
  · intro c p s entry
    obtain ⟨final,run,st,_,_,_,result⟩ := execution entry
    exact ⟨final,run.serial,result,st.ordinary,authorized entry⟩
  · intro c p s entry
    obtain ⟨final,run,_,pc,_⟩ := execution entry
    exact ⟨final,run.serial,pc,fun _ other => Retires.unique other run.serial⟩
  · intro c p s entry slots size safe
    obtain ⟨final,run,_,pc,_,_,result⟩ := execution entry
    refine ⟨final,run.serial,result,run.schedule slots size safe,?_,?_⟩
    · simpa only [applyPeerWrites_regs] using pc
    · simpa only [applyPeerWrites_regs] using result.1
  · intro c p q s t left right handle header
    obtain ⟨sf,one,_⟩ := execution left
    obtain ⟨tf,two,_⟩ := execution right
    exact ⟨sf,tf,one.serial,two.serial,public_trace left.1 handle header⟩
  · intro c p s entry
    obtain ⟨final,run,st,_,_,_,result⟩ := execution entry
    exact ⟨final,run.serial,result,st⟩
  · refine ⟨rfl, Peer.RISCV64.equal.timing, ?_⟩
    intro c p s entry
    obtain ⟨final,run,_⟩ := execution entry
    refine ⟨final,run.serial,?_⟩
    by_cases miss : c.score p s = 0#64 <;>
      simp only [trace,beforeCall,afterCall,selection,miss,if_true,if_false,List.length_map,
        List.length_append,List.length_cons,List.length_nil] <;> omega
  · intro c p s entry
    obtain ⟨final,run,st,_⟩ := execution entry
    exact ⟨final,run.serial,st.tags,st.effects,st.cycles,st.choices⟩

#print axioms equal
end Libp2p.OnAppScore.RISCV64
