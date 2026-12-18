import Proofs.MplexEmitBounds
import Requirements.MplexEmitX86_64Equal
import Proofs.MplexEmitX86_64Timing
namespace Libp2p.MplexEmit.X86_64
open X86
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)


set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false


private theorem walk_length (run : Block) (src dst : Word) (back : Bool) (n : Nat)
    (path : List (Fin 166)) (size : ∀ a d js, (run a d js).length = js.length) :
    (walk (fun a d => run a d path) src dst back n).length = n * path.length := by
  induction n generalizing src dst with
  | zero => simp [walk]
  | succ n ih =>
    rw [walk,List.length_append,ih,size,Nat.succ_mul,Nat.add_comm]

theorem traceLength (b base stack input output result : Word) (q : Request) (e : Edge) :
    (traceAt b base stack input output result q e).length ≤ 288 := by
  obtain ⟨op,s⟩ := e
  let run := block b base stack input output result q s
  have size : ∀ a d js, (run a d js).length = js.length := by
    intro a d js
    exact List.length_map _
  have bound (v : Word) : (bytes v).length ≤ 10 := by
    simpa only [bytes,List.length_map] using VarintPut.reference_length_le (UInt64.ofBitVec v)
  have wire (h : Header) : (wireTrace run stack (output+s.pos q) q h).length ≤ 125 := by
    simp only [wireTrace,List.length_append,walk_length run _ _ _ _ _ size,size,
      List.length_cons,List.length_nil]
    have k := bound (key q h)
    have l := bound h.length
    omega
  have dec : (decimalTrace run stack (name q).length).length ≤ 160 := by
    simp only [decimalTrace,walk_length run _ _ _ _ _ size,List.length_cons,List.length_nil]
    have := nameBound q
    omega
  have nm : (nameTrace run stack (output+s.pos q) q).length ≤ 120 := by
    simp only [nameTrace,walk_length run _ _ _ _ _ size,List.length_cons,List.length_nil]
    have := nameBound q
    omega
  dsimp only [run] at size wire dec nm
  cases op <;> simp only [traceAt,List.length_append,size,List.length_cons,List.length_nil]
  all_goals try decide
  all_goals try
    split <;> simp only [size,List.length_cons,List.length_nil] <;> decide
  case publish h _ =>
    have d := wire (dataHeader q s h)
    omega
  all_goals
    have r := wire (resetHeader s)
    have o := wire (openHeader q)
    have c := wire (closeHeader s)
    omega

end Libp2p.MplexEmit.X86_64
