import Proofs.ShellUdpReadX86_64MacOSPoll
namespace Libp2p.ShellUdpRead.X86_64.MacOS
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 280000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {τ : Word} {q : Request}


variable {p : Request} {old : Mem} {d : Drain} {read : Service}

theorem written (s : Cpu) (p : Request) (n : Nat) (m : Mem) :
    append s p n m = publish s p n m := by
  simp [append,publish,mark1,mark2,mark3,mark4,store,word,BitVec.ofNat_add,BitVec.add_assoc]

theorem loop (e : Boundary r τ b s q) (linked : Linked r τ b s q)
    (plan : Plan .macos read p d) (valid : Valid p) (extent : p.extent = q.extent)
    (index : p.index = q.index) (socket : p.socket = q.socket)
    (good : Good τ s q old m) (hdr : Header s p m)
    (h : StateAt b s 31 m v) (c : cursor s q v) :
    runLoop r τ b s q d p v old := by
  induction plan generalizing old m v with
  | full short =>
    obtain ⟨u,r,h1,_⟩ := roomStep e good.stable h c valid hdr
    rw [if_pos short] at h1
    rw [runLoop]
    exact ⟨u,r,finish e h1 good⟩
  | @stop d p space _ bound bad =>
    have partner : Partner s q p := ⟨valid,extent,index,socket,space,e.stackAlignment⟩
    rw [runLoop]
    apply poll e linked partner good hdr h c bound
    intro x mem exp atExit _ _ g _
    rw [bad] at atExit
    exact finish e atExit g
  | @next d addr p tail space _ bound decoded _ ih =>
    have partner : Partner s q p := ⟨valid,extent,index,socket,space,e.stackAlignment⟩
    rw [runLoop]
    apply poll e linked partner good hdr h c bound
    intro x mem exp test cx cnt g f
    rw [decoded] at test cnt
    obtain ⟨ptr,len⟩ := cnt rfl
    obtain ⟨y,r,h1,c1⟩ := recordStep e g f valid extent space index.symm bound test cx ptr len
    obtain ⟨g1,f1⟩ := publishOK (n:=d.bytes.length) e g f valid extent space
    refine ⟨y,r,?_⟩
    rw [written]
    exact ih (advanced valid space bound).1 extent index socket g1 f1 h1 c1

theorem run (e : Boundary r τ b s q) (linked : Linked r τ b s q)
    (legal : Permitted read) : Executed r τ b s q read := by
  obtain ⟨u,r,h,ct,ev,arg⟩ := saveAll e
  have localMem : Stable (temporary τ s) s.mem (initial s) := spillOk6
  have g : Good τ s q s.mem (initial s) := localGood localMem (saveOK s)
  obtain ⟨v,path,h1,c⟩ := indexStep e g.stable h ct ev arg
  have hdr : Header s q s.mem := ⟨e.extent,e.offset,e.count⟩
  exact ⟨v,singleAppend r path,loop e linked (accounting .macos e.valid legal).1
    e.valid rfl rfl rfl g (hdr.frameStable e localMem) h1 c⟩

end Libp2p.ShellUdpRead.X86_64.MacOS
