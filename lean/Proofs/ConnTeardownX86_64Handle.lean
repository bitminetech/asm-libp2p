import Models.ConnTeardownX86_64Events
import Proofs.ConnTeardownX86_64Scratch
import Proofs.ConnTeardownX86_64Facts

namespace Libp2p.ConnTeardown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem generation (e : Boundary rights c s) {r : StreamKill.Request} (member : Member c.a.q r)
    (h : At c s t (c.base+233))
    (in0 : t.regs.rdi = c.a.state)
    (in3 : t.regs.rcx = c.a.stream r)
    (in5 : t.regs.r9 = word r.free.streams)
    (val41 : (view t.mem).read64 (c.a.stream r) = x)
    (val43 : (view t.mem).read64 (c.frame+88) = y) :
    ∃ u, Segment rights c.base t (generationEvents c r) u ∧ At c s u (c.base+248) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rcx = c.a.stream r ∧
      u.regs.r9 = word r.free.streams ∧
      u.regs.r10 = (x <<< 32) ∧
      u.regs.r11 = (y ||| (x <<< 32)) := by
  have image := loaded e h.frame
  have ok42 := (e.reads (c.a.stream r) (.inr (.inl (by simpa [word] using (Args.readWord.streamField r member 0 (by decide) (by decide))))))
  have get42 : peek t.mem (c.a.stream r) = x := by
    rw [readView]
    exact val41
  have ok44 := (e.reads (c.frame+88) (.inl ⟨88,by decide,by decide,by decide,rfl⟩))
  have get44 : peek t.mem (c.frame+88) = y := by
    rw [readView]
    exact val43
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in0 in3 in5 ok42 get42 ok44 get44
  let path : List (Fin 213) := [42, 43, 44, 45]
  have run : Located c.base t path ∧ trace t path = (generationEvents c r) ∧ (∀ o ∈ (generationEvents c r), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      generationEvents,
      h.ipAt,h.stack,h.live,image,in0,in3,in5,ok42,get42,ok44,get44]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      generationEvents,
      h.ipAt,h.stack,h.live,image,in0,in3,in5,ok42,get42,ok44,get44]
  have mem : (view u.mem) = (view t.mem) := by
    rw [raw]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact h.saved
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      generationEvents,
      h.ipAt,h.stack,h.live,image,in0,in3,in5,ok42,get42,ok44,get44]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      generationEvents,
      h.ipAt,h.stack,h.live,image,in0,in3,in5,ok42,get42,ok44,get44] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      generationEvents,
      h.ipAt,h.stack,h.live,image,in0,in3,in5,ok42,get42,ok44,get44]

theorem stamp (e : Boundary rights c s) {r : StreamKill.Request}
    (h : At c s t (c.base+248))
    (in0 : t.regs.rdi = c.a.state)
    (in3 : t.regs.rcx = c.a.stream r)
    (in5 : t.regs.r9 = word r.free.streams)
    (in6 : t.regs.r10 = x)
    (in7 : t.regs.r11 = y) :
    ∃ u, Segment rights c.base t (stampEvents c) u ∧ At c s u (c.base+283) ∧
      (view u.mem) = ((((view t.mem).write64 (c.frame+224) (y)).write64 (c.frame+152) ((x >>> 32))).write64 (c.frame+232) ((7#64))) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rcx = c.a.stream r ∧
      u.regs.r9 = word r.free.streams := by
  have image := loaded e h.frame
  have ok46 := (e.writes (c.frame+224) (.inl ⟨224,by decide,by decide,by decide,rfl⟩))
  let m46 := poke t.mem (c.frame+224) (y)
  have fr46 : Same c s m46 := Same.writeAt e h.frame (.inl ⟨224,by decide,by decide,by decide,rfl⟩) _
  have image46 := loaded e fr46
  have ok48 := (e.writes (c.frame+152) (.inl ⟨152,by decide,by decide,by decide,rfl⟩))
  let m48 := poke m46 (c.frame+152) ((x >>> 32))
  have fr48 : Same c s m48 := Same.writeAt e fr46 (.inl ⟨152,by decide,by decide,by decide,rfl⟩) _
  have image48 := loaded e fr48
  have ok50 := (e.writes (c.frame+232) (.inl ⟨232,by decide,by decide,by decide,rfl⟩))
  let m50 := poke m48 (c.frame+232) ((7#64))
  have fr50 : Same c s m50 := Same.writeAt e fr48 (.inl ⟨232,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m46,m48,m50] at image in0 in3 in5 in6 in7 ok46 image46 ok48 image48 ok50
  let path : List (Fin 213) := [46, 47, 48, 49, 50]
  have run : Located c.base t path ∧ trace t path = (stampEvents c) ∧ (∀ o ∈ (stampEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      stampEvents,m46,m48,m50,
      h.ipAt,h.stack,h.live,image,in0,in3,in5,in6,in7,ok46,image46,ok48,image48,ok50]
  let u := roll t path
  have raw : u.mem = m50 := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      stampEvents,m46,m48,m50,
      h.ipAt,h.stack,h.live,image,in0,in3,in5,in6,in7,ok46,image46,ok48,image48,ok50]
  have mem : (view u.mem) = ((((view t.mem).write64 (c.frame+224) (y)).write64 (c.frame+152) ((x >>> 32))).write64 (c.frame+232) ((7#64))) := by
    rw [raw]
    simp only [m46,m48,m50,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e (Slots.scratch e h.saved 224 (by decide) (by decide) (by decide) (y)) 152 (by decide) (by decide) (by decide) ((x >>> 32))) 232 (by decide) (by decide) (by decide) ((7#64)))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr50,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      stampEvents,m46,m48,m50,
      h.ipAt,h.stack,h.live,image,in0,in3,in5,in6,in7,ok46,image46,ok48,image48,ok50]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      stampEvents,m46,m48,m50,
      h.ipAt,h.stack,h.live,image,in0,in3,in5,in6,in7,ok46,image46,ok48,image48,ok50] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      stampEvents,m46,m48,m50,
      h.ipAt,h.stack,h.live,image,in0,in3,in5,in6,in7,ok46,image46,ok48,image48,ok50]

theorem links (e : Boundary rights c s) {r : StreamKill.Request} (member : Member c.a.q r)
    (h : At c s t (c.base+283))
    (in0 : t.regs.rdi = c.a.state)
    (in3 : t.regs.rcx = c.a.stream r)
    (in5 : t.regs.r9 = word r.free.streams)
    (val52 : (view t.mem).read64 (c.a.stream r+112) = r.free.next) :
    ∃ u, Segment rights c.base t (linksEvents c r) u ∧ At c s u (c.base+322) ∧
      (view u.mem) = ((((view t.mem).write64 (c.frame+168) ((-1#64))).write64 (c.frame+160) (r.free.next)).write64 (c.frame+112) ((0#64))) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rcx = c.a.stream r ∧
      u.regs.r9 = word r.free.streams ∧
      u.regs.r11 = r.free.next := by
  have image := loaded e h.frame
  have ok52 := (e.writes (c.frame+168) (.inl ⟨168,by decide,by decide,by decide,rfl⟩))
  let m52 := poke t.mem (c.frame+168) ((-1#64))
  have fr52 : Same c s m52 := Same.writeAt e h.frame (.inl ⟨168,by decide,by decide,by decide,rfl⟩) _
  have image52 := loaded e fr52
  have ok53 := (e.reads (c.a.stream r+112) (.inr (.inl (.streamField r member 112 (by decide) (by decide)))))
  have get53 : peek m52 (c.a.stream r+112) = r.free.next := by
    rw [readView]
    simp only [m52,writeView]
    rw [Unchanged.whole (p:=c.a.stream r+112) (keepStore _ _ (p:=c.frame+168) (fun y hx hy => e.stackApart y (e.slot _ ⟨168,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.streamField r member 112 (by decide) (by decide)) hy)))]
    exact val52
  have ok54 := (e.writes (c.frame+160) (.inl ⟨160,by decide,by decide,by decide,rfl⟩))
  let m54 := poke m52 (c.frame+160) (r.free.next)
  have fr54 : Same c s m54 := Same.writeAt e fr52 (.inl ⟨160,by decide,by decide,by decide,rfl⟩) _
  have image54 := loaded e fr54
  have ok56 := (e.writes (c.frame+112) (.inl ⟨112,by decide,by decide,by decide,rfl⟩))
  let m56 := poke m54 (c.frame+112) ((0#64))
  have fr56 : Same c s m56 := Same.writeAt e fr54 (.inl ⟨112,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m52,m54,m56] at image in0 in3 in5 ok52 image52 ok53 get53 ok54 image54 ok56
  let path : List (Fin 213) := [51, 52, 53, 54, 55, 56]
  have run : Located c.base t path ∧ trace t path = (linksEvents c r) ∧ (∀ o ∈ (linksEvents c r), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      linksEvents,m52,m54,m56,
      h.ipAt,h.stack,h.live,image,in0,in3,in5,ok52,image52,ok53,get53,ok54,image54,ok56]
  let u := roll t path
  have raw : u.mem = m56 := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      linksEvents,m52,m54,m56,
      h.ipAt,h.stack,h.live,image,in0,in3,in5,ok52,image52,ok53,get53,ok54,image54,ok56]
  have mem : (view u.mem) = ((((view t.mem).write64 (c.frame+168) ((-1#64))).write64 (c.frame+160) (r.free.next)).write64 (c.frame+112) ((0#64))) := by
    rw [raw]
    simp only [m52,m54,m56,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e (Slots.scratch e h.saved 168 (by decide) (by decide) (by decide) ((-1#64))) 160 (by decide) (by decide) (by decide) (r.free.next)) 112 (by decide) (by decide) (by decide) ((0#64)))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr56,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      linksEvents,m52,m54,m56,
      h.ipAt,h.stack,h.live,image,in0,in3,in5,ok52,image52,ok53,get53,ok54,image54,ok56]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      linksEvents,m52,m54,m56,
      h.ipAt,h.stack,h.live,image,in0,in3,in5,ok52,image52,ok53,get53,ok54,image54,ok56] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      linksEvents,m52,m54,m56,
      h.ipAt,h.stack,h.live,image,in0,in3,in5,ok52,image52,ok53,get53,ok54,image54,ok56]


end Libp2p.ConnTeardown.X86_64
