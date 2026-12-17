import Proofs.ShellDropX86_64WindowsCheck
namespace Libp2p.ShellDrop.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem} {l : Lease} {q : Request}
open ShellConnEvent


def AtClose (b : Word) (s : Cpu) (l : Lease) (q : Request) (u : Cpu) : Prop :=
  u.rip = api b ∧ u.ms = none ∧ Kept s u ∧ u.regs.rsp = link s ∧
  u.mem = (result s q).writeSize .q (link s) (resume b) ∧ u.regs.rcx = l.socket ∧ ret u = resume b

theorem take (e : Boundary r b s l q) (ok : Fits q) (h : Checked b s q v) :
    ∃ u, Single r b v (takeTrace b s q) u ∧ AtClose b s l q u := by
  obtain ⟨ip,alive,held,stk,mem,ctx,ev,err,off,count,size⟩ := h
  rw [if_pos ok] at ip
  have r3 := e.read _ _ .handle
  have v3 := e.fields _ _ .handle
  have r4 := e.read _ _ .error
  have v4 := e.fields _ _ .error
  have r5 := e.read _ _ .socket
  have v5 := e.fields _ _ .socket
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8⟩ := held
  have im := e.codeImage
  have h0 := initialOK s q
  have h1 := preserve (p:=(events s+16)) (v:=(word q.count+32)) ok h0 .w0
  have im1 := loaded e h1
  have w0 := e.write ok _ .w0
  have h2 := preserve (p:=(dest (events s) q)) (v:=32) ok h1 .w1
  have im2 := loaded e h2
  have w1 := e.write ok _ .w1
  have h3 := preserve (p:=(dest (events s) q+8)) (v:=6) ok h2 .w2
  have im3 := loaded e h3
  have w2 := e.write ok _ .w2
  have h4 := preserve (p:=(dest (events s) q+16)) (v:=q.handle) ok h3 .w3
  have im4 := loaded e h4
  have w3 := e.write ok _ .w3
  have h5 := preserve (p:=(dest (events s) q+24)) (v:=q.value) ok h4 .w4
  have im5 := loaded e h5
  have w4 := e.write ok _ .w4
  have h6 := preserve (p:=(entry s)) (v:=(-1)) ok h5 .w5
  have im6 := loaded e h6
  have w5 := e.write ok _ .w5
  have h7 := preserve (p:=(entry s+16)) (v:=0) ok h6 .w6
  have im7 := loaded e h7
  have w6 := e.write ok _ .w6
  have h8 := preserve (p:=(entry s+24)) (v:=0) ok h7 .w7
  have im8 := loaded e h8
  have w7 := e.write ok _ .w7
  have call := e.apiTarget
  have push := e.linkW
  have ra : ((result s q).writeSize .q (link s) (resume b)).readSize .q (link s) = resume b :=
    readStored _ _ _
  simp [entry,events,errorPtr,frame,api,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,ret,link,dest,result,commit,appendRecord,record,count_eq ok,ok,e.closed,Request.length] at r3 v3 r4 v4 r5 v5 ip stk mem ctx ev err off count size im1 w0 im2 w1 im3 w2 im4 w3 im5 w4 im6 w5 im7 w6 im8 w7 call push ra
  apply execute e (xs:=takePath)
  simp [AtClose,takePath,takeTrace,Located,trace,roll,effect,Kept,permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,
      Value.isZero,Cpu.undefBit,Value.writeView,entry,events,errorPtr,frame,api,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,ret,link,(show Value.trunc .d 32#64 = 32#64 by decide),(show Value.trunc .d 1#64 = 1#64 by decide),(show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 3#64 = 3#64 by decide),(show Value.trunc .d 6#64 = 6#64 by decide),
    dest,result,commit,appendRecord,record,count_eq ok,ok,e.closed,Request.length,
    BitVec.add_comm (BitVec.ofNat 64 q.cursor) s.regs.rsi,alive,im,k0,k1,k2,k3,k4,k5,k6,k7,k8,r3,v3,r4,v4,r5,v5,ip,stk,mem,ctx,ev,err,off,count,size,im1,w0,im2,w1,im3,w2,im4,w3,im5,w4,im6,w5,im7,w6,im8,w7,call,push,ra]

end Libp2p.ShellDrop.X86_64.Windows
