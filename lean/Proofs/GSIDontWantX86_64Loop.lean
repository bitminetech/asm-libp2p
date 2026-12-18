import Proofs.GSIDontWantX86_64Launch
namespace Libp2p.GSIDontWant.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)


variable {cur cell count : Word} {x : Entry} {n : Nat}
theorem append {ks js : List Block} {v : Cpu}
    (h : Chain r b s t u ks) (g : Chain r b s u v js) :
    Chain r b s t v (ks ++ js) := by
  induction ks generalizing t with
  | nil => rw [Chain] at h; subst t; exact g
  | cons k ks ih =>
    obtain ⟨y,piece,tail⟩ := h
    exact ⟨y,piece,ih tail⟩

theorem deliver (e : Boundary r b s q) (d : Live s t (if eligible q cur x then b+142 else b+194))
    (mem : t.mem = m) (st : Stable (Rest s q) (saved s) m) (p : ptr t = ptr s) (src : arg t = arg s) (num : t.regs.rdx = word n) (ix : t.regs.rcx = cur) (loc : t.regs.r8 = cell) (h : RowAt r b s q cur cell x n m) (span : x.packet.heap.extent = q.size) :
    ∃ u, Chain r b s t u (delivery q cur cell x) ∧ Live s u (b+194) ∧
      Stable (Rest s q) (saved s) u.mem ∧ u.mem = next b s q cur n cell x m ∧ ptr u = ptr s ∧ arg u = arg s ∧ u.regs.rdx = word n ∧ u.regs.rcx = cur ∧ u.regs.r8 = cell := by
  by_cases yes : eligible q cur x
  · rw [if_pos yes] at d
    simp only [next,if_pos yes]
    exact sendOne e d mem st p src num ix loc h span yes
  · rw [if_neg yes] at d
    simp only [next,delivery,if_neg yes]
    exact ⟨t,rfl,d,mem.symm ▸ st,mem,p,src,num,ix,loc⟩

theorem loop (e : Boundary r b s q) (xs : List Entry) (d : Live s t (b+56)) (mem : t.mem = m)
     (st : Stable (Rest s q) (saved s) m) (p : ptr t = ptr s) (src : arg t = arg s) (num : t.regs.rdx = word xs.length) (ix : t.regs.rcx = cur) (loc : t.regs.r8 = cell)
    (rows : RowsAt r b s q cur cell xs m) (peers : Peers q cur xs) (size : xs.length ≤ 65535) :
    ∃ u, Chain r b s t u (scan q cur cell xs) ∧ Live s u (b+214) ∧
      Stable (Rest s q) (saved s) u.mem ∧ u.mem = reference (submit b s) q cur cell xs m := by
  induction xs generalizing t m cur cell with
  | nil =>
    obtain ⟨v,run,d,vm,_⟩ := readTest e d mem st p src num ix loc
    rw [if_pos (by rfl)] at d
    exact ⟨v,⟨v,run,rfl⟩,d,vm.symm ▸ st,vm⟩
  | cons x xs ih =>
    have nz : word (x::xs).length ≠ 0#64 := by simp only [word,List.length_cons] at *; bv_omega
    have dec : word (x::xs).length - 1 = word xs.length := by
      rw [List.length_cons,word,BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
    obtain ⟨v,test,d,mem,p,src,num,ix,loc⟩ := readTest e d mem st p src num ix loc
    rw [if_neg nz] at d
    obtain ⟨row,tail⟩ := rows
    obtain ⟨_,span,_,peers⟩ := peers
    obtain ⟨w,g,d,mem,p,src,num,ix,loc⟩ := selectPeer e d mem st p src num ix loc row
    obtain ⟨y,run,d,st,memory,p,src,num,ix,loc⟩ := deliver e d mem st p src num ix loc row span
    obtain ⟨z,adv,d,mem,p,src,num,ix,loc⟩ := advance e d rfl st p src num ix loc
    rw [List.length_cons] at memory
    rw [← memory] at tail
    obtain ⟨u,body,d,st,out⟩ := ih d mem st p src (num.trans dec) ix loc tail peers
      (by simp only [List.length_cons] at size; omega)
    rw [memory] at out
    rw [scan]
    exact ⟨u,⟨v,test,append (append g run) ⟨z,adv,body⟩⟩,d,st,out⟩

theorem enter (e : Boundary r b s q) :
    ∃ u, Chain r b s s u (.code 0 0 startPath :: (if q.threshold = 0 then [] else [.code 0 0 thresholdPath])) ∧
      Live s u (if active q then b+38 else b+214) ∧ u.mem = saved s ∧ ptr u = ptr s ∧ arg u = arg s := by
  obtain ⟨v,run,d,mem,p,src,th⟩ := start e
  by_cases hz : q.threshold = 0
  · rw [if_pos hz] at d
    rw [if_pos hz,if_neg (show ¬active q from fun h => h.1 hz)]
    exact ⟨v,⟨v,run,rfl⟩,d,mem,p,src⟩
  rw [if_neg hz] at d
  obtain ⟨u,step,d,rest⟩ := thresholdCheck e d mem p src th
  simp only [if_neg hz,active,and_iff_right hz]
  exact ⟨u,⟨v,run,u,step,rfl⟩,d,rest⟩

theorem execute (e : Boundary r b s q) :
    ∃ u, Chain r b s s u ((.code 0 0 startPath :: (if q.threshold = 0 then [] else [.code 0 0 thresholdPath])) ++
      (if active q then .code 0 0 beginScanPath :: scan q q.start q.first q.rows else [])) ∧
      Live s u (b+214) ∧ Stable (Rest s q) (saved s) u.mem ∧ u.mem = result b s q := by
  obtain ⟨v,path,d,mem,p,src⟩ := enter e
  by_cases ok : active q
  · rw [if_pos ok] at d
    obtain ⟨w,run,d,mem,p,src,num,ix,loc⟩ := loadScan e d mem p src
    obtain ⟨u,tail,d,st,out⟩ := loop e q.rows d mem (self _ _) p src num ix loc (e.rows ok) e.valid.peers e.valid.count
    rw [if_pos ok,result,if_pos ok]
    exact ⟨u,append path ⟨w,run,tail⟩,d,st,out⟩
  rw [if_neg ok] at d
  rw [if_neg ok,List.append_nil,result,if_neg ok]
  exact ⟨v,path,d,by rw [mem]; exact (self _ _),mem⟩

theorem verified (e : Boundary r b s q) :
    ∃ t, Run r b s t q ∧ Preserved s t ∧ t.regs.rax = 0 ∧
      t.mem = result b s q ∧ Outcome q ∧ Footprint s t q := by
  obtain ⟨v,body,d,st,memory⟩ := execute e
  have h := allChanges st
  obtain ⟨u,last,abi,status,mem⟩ := restore e d h
  refine ⟨u,?_,abi,status,mem.trans memory,outcome e.valid,?_⟩
  · exact append body (js:=[.code 0 0 exitPath]) ⟨u,last,rfl⟩
  · rw [Footprint,mem]
    exact h

end Libp2p.GSIDontWant.X86_64
