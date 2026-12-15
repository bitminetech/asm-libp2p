import Proofs.ConnOutRISCV64Safety

noncomputable section
namespace Libp2p.ConnOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


theorem bound (run : Run c p s t) : count c ≤ 14*c.q.message.count+70 := by
  obtain ⟨_,_,_,_,_,ms,_,_,ns,_⟩ := run
  have term : MsPut.RISCV64.TerminationClaim := MsPut.RISCV64.equal.termination
  obtain ⟨_,_,len,_⟩ := term _ _ _ _ _ _ _ _ ms
  change (encodingTrace c).length ≤ _ at len
  have timing : NoiseOut.RISCV64.TimingClaim := NoiseOut.RISCV64.equal.timing
  obtain ⟨_,_,len'⟩ := timing.2 _ _ _ ns
  have limit : (NoiseOut.RISCV64.trace c.noise).length ≤ 14 := by rw [len'];split <;> first | decide | (split <;> decide)
  have total : c.q.message.total ≤ c.q.message.count+2 := by
    unfold MsPut.Request.total MsPut.Request.length MsPut.Request.width
    split <;> omega
  have copyLen (i n : Nat) : (copying c i n).length = 7*n+1 := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih => simp [copying,ih];omega
  by_cases f : fits c.q <;>
    simp [count,localTrace,initial,between,afterCall,prepare,restore,copyLen,f] <;> omega

theorem path {d : Call} (e : Boundary c p s) (g : Boundary d p t)
    (same : SamePublic c.q d.q) (base : c.base = d.base) (conn : c.conn = d.conn)
    (src : c.src = d.src) (slice : c.slice = d.slice) (stack : c.stack = d.stack) :
    initial c = initial d ∧ encodingTrace c = encodingTrace d ∧ between c = between d ∧
    NoiseOut.RISCV64.trace c.noise = NoiseOut.RISCV64.trace d.noise ∧ afterCall c = afterCall d := by
  obtain ⟨⟨off,cnt⟩,used,transport⟩ := same
  have total : c.q.message.total = d.q.message.total := by
    simp only [MsPut.Request.total,MsPut.Request.width,MsPut.Request.short,MsPut.Request.length,cnt]
    split <;> rfl
  have frame : c.frameBase = d.frameBase := by rw [Call.frameBase,Call.frameBase,stack]
  have loop (i n : Nat) : copying c i n = copying d i n := by
    induction n generalizing i with
    | zero => simp [copying,base]
    | succ n ih => simp only [copying,ih,frame,base,dest,conn,used]
  refine ⟨by simp only [initial,base,frame],?_,by simp only [between,base,frame],?_,?_⟩
  · simp only [encodingTrace,Call.encoder,Call.buf,base,frame,src,slice,
      MsPut.RISCV64.publicTrace,MsPut.RISCV64.headerTrace,MsPut.source,MsPut.dest,
      MsPut.Request.width,MsPut.Request.short,MsPut.Request.length,cnt,off]
    by_cases short : d.q.message.count < 128 <;> simp [short] <;> try rfl
  · have samePublic : NoiseOut.RISCV64.PublicSame c.noise d.noise := by
      refine ⟨?_,?_,?_,conn,?_,?_,(mode e).trans (transport.trans (mode g).symm)⟩ <;>
        simp only [Call.noise,Call.buf,base,frame,used,total]
    have sites : NoiseOut.RISCV64.callSites c.noise = NoiseOut.RISCV64.callSites d.noise := by
      simp only [NoiseOut.RISCV64.callSites,samePublic.used,samePublic.request,samePublic.transport]
    unfold NoiseOut.RISCV64.trace NoiseOut.RISCV64.callTrace
    rw [sites]
    apply List.map_congr_left
    intro i _
    simp only [NoiseOut.RISCV64.eventAt,NoiseOut.RISCV64.sitePC,samePublic.base,samePublic.input,
      samePublic.output,samePublic.connection]
  · simp only [afterCall,prepare,restore,fits,loop,total,used,base,Call.buf,frame]

end Libp2p.ConnOut.RISCV64
