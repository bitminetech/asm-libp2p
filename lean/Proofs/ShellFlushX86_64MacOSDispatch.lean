import Proofs.ShellFlushX86_64MacOSCount
namespace Libp2p.ShellFlush.X86_64.MacOS
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {τ : Word} {q : ShellConnEvent.Request} {l : ShellDrop.Lease}


variable {res : Result} {tr : List Observation} {y : Cpu}

theorem dispatch (e : Boundary r τ b s q l) (linked : Linked r τ b s q l) (space : 64 ≤ q.room)
    (fit : res.sent ≤ used s) (status : res.status = 0) (bound : res.error < 2^64)
    (path : Single r b y tr v) (lv : StateAt b s (destination res) v.mem v)
    (cv : cursor s (word res.sent) (word (used s)) (word res.error) v)
    (stable : Stable (temporary τ s) s.mem v.mem) (save : saved s v.mem) :
    report r b s q l res (arrived τ s q res) y tr := by
  have h := localGood (q:=q) stable save
  have head := Header.start e stable
  unfold destination at lv
  by_cases fatal : res.error ≠ 0
  · rw [if_neg fatal] at lv
    rw [report,if_pos fatal]
    by_cases empty : res.sent = 0
    · rw [if_pos empty] at lv ⊢
      refine release e linked space fit fatal path lv cv h ?_ ?_
      · simpa only [closedEvent,empty,if_true,Nat.add_zero] using head
      exact endResult status (w:=s.mem) (fun ne => (ne empty).elim) (by simp [finish,empty,fatal])
    · rw [if_neg empty] at lv ⊢
      refine notify e linked space fit empty bound path lv cv h head ?_
      exact endResult status (w:=s.mem) (fun _ ok => (fatal ok).elim) (by simp [finish,afterEvent,empty,fatal])
  have ok := Classical.byContradiction fatal
  rw [if_pos ok] at lv
  rw [report,if_neg fatal]
  have limit := e.limit
  have zero : word res.sent = 0#64 ↔ res.sent = 0 := by
    rw [← BitVec.toNat_inj]
    simp [word]
    omega
  obtain ⟨u,choose,lu,cu⟩ := compactStep e h.stable lv cv
  simp only [zero] at lu
  by_cases empty : res.sent = 0
  · rw [if_pos empty] at lu ⊢
    refine complete e (singleAppend path choose) lu.current (m:=s.mem) ?_ ?_
    · rw [lu.2.2.2.2];exact h
    exact endResult status (w:=s.mem) (fun ne => (ne empty).elim) (by simp [finish,empty,ok])
  rw [if_neg empty] at lu ⊢
  obtain ⟨t,pre,atT,p0,p1,p2,mem⟩ := moveStep e linked h.stable lu cu
  have scratch : Stable (Workspace τ s) v.mem t.mem := by rw [mem]; exact moveSafe _ _
  have ht := h.temp scratch
  have localT := thenWrite stable (tempOnly scratch)
  obtain ⟨call,job⟩ := moveCall e linked ht.stable fit atT p0 p1 p2 mem
  obtain ⟨z,serial,⟨keep,pc,sp,live⟩,body,bytes⟩ := compacted fit p2 call job
  refine ⟨t,singleAppend path (singleAppend choose pre),call,job,z,serial,?_⟩
  obtain ⟨_,_,held,stk,back,cur⟩ := atT
  have lz : StateAt b s 190 z.mem z :=
    ⟨pc.trans back,live,by rw [sp,stk,link,BitVec.sub_add_cancel],held.combine keep,rfl⟩
  have onlyData : Stable (output s q) t.mem z.mem :=
    widen body (fun _ hit => .inl (bodyEntry hit))
  have hz : Good τ s q z.mem z.mem :=
    ⟨thenWrite ht.stable (widen onlyData (fun _ hit => .inr hit)),fun _ _ => rfl,ht.save.output e onlyData⟩
  have data := Header.keep e (Header.start e localT) body (bodyApart e)
  have moved := shifted e localT body bytes
  have diff : word (used s) - word res.sent = word (used s-res.sent) := by
    have eq := congrArg (BitVec.ofNat 64) (Nat.sub_add_cancel fit)
    rw [BitVec.ofNat_add] at eq
    unfold word
    rw [← eq,BitVec.add_sub_cancel]
  rw [diff] at cur
  obtain ⟨w,count,lw,cw⟩ := countStep e hz.stable lz (cur.keep keep)
  refine notify e linked space fit empty bound count lw.current cw
    (m:=store z.mem (context s+24) (word (used s-res.sent))) ?_ ?_ ?_
  · rw [lw.2.2.2.2]
    exact Good.put e hz 24 (by decide) _
  · rw [lw.2.2.2.2]
    exact Header.change e data _
  · exact endResult status (w:=z.mem) (fun _ _ => moved) (by simp [finish,afterEvent,empty,ok])

theorem run (e : Boundary r τ b s q l) (linked : Linked r τ b s q l) (send : Service)
    (legal : Permitted 35 (used s) send) :
    let res := reference q (used s) send
    let out := arrived τ s q res
    launch r τ b s q l send out (report r b s q l res out) := by
  dsimp only
  apply beginFlush e send legal
  · intro u early abi status same
    have none : reference q (used s) send = ⟨(reference q (used s) send).status,0,0⟩ := by
      unfold reference
      split <;> first | rfl | (split <;> first | rfl | omega)
    refine ⟨abi,⟨status,s.mem,?_,?_⟩,localOnly same⟩
    · rw [none];intro bad;exact (bad rfl).elim
    · rw [none]
      simpa only [finish,if_true,true_or] using same
  · intro nonempty space y tr v path lv cv stable save
    have act := (pump_plan legal (used s) 0 (by omega) (by omega)).account
    simp only [reference,if_neg nonempty,if_neg (Nat.not_lt.mpr space)] at lv cv ⊢
    exact dispatch e linked space act.2.2.1 act.1
      (by have := act.2.2.2.2.2; omega) path lv cv stable save

end Libp2p.ShellFlush.X86_64.MacOS
