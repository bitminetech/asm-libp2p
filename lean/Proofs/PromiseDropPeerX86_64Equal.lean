import Requirements.PromiseDropPeerX86_64Equal
import Proofs.PromiseDropPeerX86_64Loop
import Proofs.PromiseDropPeerX86_64Unique
import Proofs.PromiseDropPeerX86_64Schedule

namespace Libp2p.PromiseDropPeer.X86_64
open X86
open Libp2p.VarintPut.X86_64 (Observation Within)
set_option maxRecDepth 15000
set_option maxHeartbeats 2000000

variable {r : Rights} {b : Val} {s t : Cpu} {n o : Nat}

private theorem retiresBefore {rights : Rights} {base stop : Val} {s t : Cpu} {events : List Observation}
    (run : FirstReturn rights base stop s events t) (e : Observation) (seen : e ∈ events) :
    e.pc ≠ stop := by
  induction run with
  | done => simp at seen
  | next _ prior _ _ _ _ _ ih =>
    rcases List.mem_cons.mp seen with rfl | later
    · exact prior
    · exact ih later

private theorem fieldByte (base : Val) (off i extent : Nat) (inside : off + i < extent) :
    Libp2p.VarintPut.X86_64.Region base extent (base + BitVec.ofNat 64 off + BitVec.ofNat 64 i) :=
  ⟨off + i, inside, by simp [BitVec.ofNat_add, BitVec.add_assoc]⟩

private theorem readWithin {read write : Val → Prop} {o : Observation}
    {address : Val} {width : Nat} (seen : o.read = some (address, width)) (noWrite : o.write = none)
    (allowed : ∀ j < width, read (address + BitVec.ofNat 64 j)) :
    Within read write o := by
  constructor
  · intro a n h j bound
    rw [seen] at h
    obtain ⟨rfl, rfl⟩ := Option.some.inj h
    exact allowed j bound
  · intro a n h
    rw [noWrite] at h
    contradiction

private theorem writeCell (s : Cpu) (writes : List Peer) (a : Val)
    (apart : ∀ w ∈ writes, a ≠ w.1) :
    (applyWrites s writes).mem.read a = s.mem.read a := by
  induction writes generalizing s with
  | nil => rfl
  | cons w pending ih =>
    change (applyWrites {s with mem := s.mem.write w.1 w.2} pending).mem.read a = _
    rw [ih _ (fun v h => apart v (List.mem_cons_of_mem _ h))]
    exact Mem.read_write_ne _ _ _ _ (apart w List.mem_cons_self)

theorem complete (e : Boundary r b s n o) :
    ∃ t, Run r b s o t ∧ Matches s o t ∧ t.rip = caller s ∧
      t.regs.rsp = s.regs.rsp + 8 ∧ Preserved s t ∧ (events b s o).length ≤ 8*capacity+8 := by
  let pre := [0,1,2,3]
  let u := roll s pre
  obtain ⟨start,atU,ok,mem,stack,addr,count,key,prefixTrace⟩ := setup e
  have image : ImageLoaded b u.mem := by rw [mem]; exact e.codeImage
  have link : u.mem.readSize .q s.regs.rsp = caller s := by rw [mem];rfl
  have same : RowsSame s.mem u.mem (table s o) capacity := by rw [mem];exact fun _ _ => rfl
  obtain ⟨p,loc,tr,pc,live,sp,out,memory,bound⟩ :=
    scan e capacity _ atU ok image stack link addr key count (by decide)
      (fun i hi => ⟨i,hi,rfl⟩) (capacitySeparation _) same
  have full := start.append loc
  have trace : eventPath s (pre ++ p) = events b s o := by
    rw [eventPath_append,prefixTrace,tr];rfl
  have returns : (roll s (pre ++ p)).rip = caller s := by rw [roll_append];exact pc
  have run := full.firstReturn returns e.code e.externalReturn
  have saved := full.preserved
  rw [trace,roll_append] at run
  rw [roll_append] at saved
  rw [mem] at memory
  refine ⟨_,run,⟨out,live,memory,?_⟩,pc,sp,saved,?_⟩
  · rw [memory]
    exact sweep_correct _ _ _ _ _ (capacitySeparation _) (fun _ _ => rfl)
  · rw [← trace,eventPath_length,List.length_append]
    change 4 + p.length ≤ _
    omega

theorem rowWithin (e : Boundary r b s n o) (a : Val) (h : Field s o a) :
    Span s.regs.rdi n a := by
  obtain ⟨i,hi,h⟩ := h
  exact row_span e hi h

theorem scanWithin (e : Boundary r b s n o) (k : Nat) (p : Val)
    (rows : ∀ i < k, ∀ a, Span (record p i) 8 a → Field s o a) :
    ∀ ev ∈ scanTrace s.mem b s.regs.rsp (peer s) p k, Within (Readable s n) (Field s o) ev := by
  induction k generalizing p with
  | zero =>
    intro ev h
    simp only [scanTrace,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> try solve | simp [Within]
    exact readWithin rfl rfl (fun j hj => .inr (.inr ⟨j,hj,rfl⟩))
  | succ k ih =>
    have here := rows 0 (Nat.zero_lt_succ _)
    rw [record_zero] at here
    intro ev h
    rw [scanTrace] at h
    rcases List.mem_append.mp h with before|later
    · simp only [rowTrace,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at before
      rcases before with ((rfl|rfl|rfl|rfl)|hit)|(rfl|rfl|rfl) <;> try solve | simp [Within]
      · exact readWithin rfl rfl (fun j hj => .inl (rowWithin e _ (here _ ⟨j,hj,rfl⟩)))
      · split at hit <;> simp at hit
        subst ev
        constructor
        · intro a n h;contradiction
        · intro a n h j hj
          obtain ⟨rfl,rfl⟩ := Option.some.inj h
          exact here _ ⟨j,hj,rfl⟩
    · exact ih _ (fun j hj => by rw [shift_row];exact rows _ (Nat.succ_lt_succ hj)) ev later

theorem memory_safe : MemoryClaim := by
  intro r b s n o e
  obtain ⟨t,run,post,_⟩ := complete e
  refine ⟨t,run,?_,rowWithin e,?_⟩
  · intro ev h
    rcases List.mem_append.mp h with early|rest
    · simp only [setupTrace,List.mem_cons,List.not_mem_nil,or_false] at early
      rcases early with rfl|rfl|rfl|rfl <;> try solve | simp [Within]
      · exact readWithin rfl rfl (fun j hj => .inr (.inl ⟨j,hj,rfl⟩))
      · have fit := e.geometry.tableFits
        have hdr := header_before_records e.geometry
        unfold headerOffset at hdr
        exact readWithin rfl rfl (fun j hj => .inl (fieldByte _ 1440 _ _ (by omega)))
    · exact scanWithin e capacity _ (fun i hi _ ha => ⟨i,hi,ha⟩) ev rest
  · intro a outside
    rw [post.2.2.1]
    exact sweep_frame _ _ _ _ _ _ (fun i hi j h => outside ⟨i,hi,j.val,j.isLt,h⟩)

theorem stops : TerminationClaim := by
  intro r b s n o e
  obtain ⟨t,run,_,pc,_,_,len⟩ := complete e
  exact ⟨t,run,len,pc,fun _ _ other => deterministic run other,retiresBefore run⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro r b s n o e
    obtain ⟨t,run,post,_⟩ := complete e
    exact ⟨t,run,post⟩
  · intro r b s n o e
    obtain ⟨t,run,post,pc,sp,saved,_⟩ := complete e
    exact ⟨t,run,pc,sp,post.2.1,saved⟩
  · exact memory_safe
  · exact stops
  · intro r b s n o e slots len safe
    obtain ⟨t,run,post,_⟩ := complete e
    obtain ⟨u,schedule,eq⟩ := FirstReturn.schedule run slots len
      (fun w hw => (safe w hw).2.1) (fun w hw => (safe w hw).2.2.2)
    refine ⟨t,u,run,post,schedule,eq.1,eq.2,?_⟩
    intro a ha
    exact (eq.2 a).trans (writeCell _ _ _ (fun w hw h => (safe w hw).2.2.1 (h ▸ ha)))
  · intro r b s t n o e f state query stack agree
    obtain ⟨u,left,_⟩ := complete e
    obtain ⟨v,right,_⟩ := complete f
    refine ⟨u,v,left,right,?_⟩
    have same : table s o = table t o := by rw [table,table,state]
    rw [same] at agree
    rw [events,events,state,query,stack,same,scan_agrees _ _ b _ _ _ _ _ agree]
  · intro r b s n o e
    obtain ⟨t,run,post,_,_,saved,_⟩ := complete e
    exact ⟨t,run,post,saved⟩
  · exact ⟨by decide +kernel,stops⟩
  · intro r b s n o e
    obtain ⟨t,run,post,_,_,saved,_⟩ := complete e
    exact ⟨t,run,saved,post.2.1,post.2.2.1⟩

#print axioms equal

end Libp2p.PromiseDropPeer.X86_64
