import Requirements.PbNext
import Proofs.VarintGetLoop

namespace Libp2p.PbNext
open VarintGet (scan padGroup addGroup)
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

variable {q : Request} {n j : Nat}


theorem Step.fits {a b l} (st : Step q n a l j b) (h : Fits q n) : Fits q j := by
  unfold Fits at *
  cases st <;> omega

theorem Path.append {a b d xs ys k} (p : Path q n a xs j b) (s : Path q j b ys k d) :
    Path q n a (xs ++ ys) k d := by
  induction p with
  | stop => exact s
  | next h _ ih => exact .next h (ih s)

private theorem limit {xs : List UInt8} {length width slots : Nat} (h : scan slots xs = .complete length width) :
    length < 128^slots ∧ width ≤ xs.length := by
  induction slots generalizing xs length width with
  | zero =>
    cases xs with
    | nil => contradiction
    | cons b tail =>
      simp only [scan] at h
      split at h
      · cases h; simp
      split at h <;> contradiction
  | succ k ih =>
    cases xs with
    | nil => contradiction
    | cons b tail =>
      simp only [scan] at h
      rw [Nat.pow_succ]
      split at h
      · cases h
        have : 0 < 128^k := Nat.pow_pos (by decide)
        simp only [List.length_cons]
        omega
      rename_i high
      cases e : scan k tail <;> rw [e] at h
      · cases h
        have := ih e
        simp only [List.length_cons]
        omega
      all_goals contradiction


def afterScan (key : Word) (n i : Nat) (a : Word) : VarintGet.Result → Nat × Stage
  | .complete len width => (n+width,.parsed key (a + (word len <<< (7*i))))
  | _ => (0,.report invalid)

theorem carry (key : Word) (n i : Nat) (a : Word) (b : UInt8) (r : VarintGet.Result) :
    afterScan key (n+1) (i+1) (addGroup b i a) r = afterScan key n i a (padGroup b r) := by
  cases r with
  | complete v w =>
    have h := congrArg Prod.fst (VarintGet.pad_scaled b i w v a)
    change addGroup b i a + (word v <<< (7*(i+1))) =
        a + (word (b.toNat % 128 + 128*v) <<< (7*i)) at h
    simp only [afterScan,padGroup,h,show n+1+w = n+(w+1) by omega]
  | _ => rfl

theorem headByte {x xs} (tail : q.input.drop n = x :: xs) :
    n < q.input.length ∧ byteAt q n = x.toBitVec ∧ q.input.drop (n+1) = xs := by
  have h := congrArg List.length tail
  rw [List.length_drop,List.length_cons] at h
  refine ⟨by omega,?_,?_⟩
  · unfold byteAt
    rw [← List.head?_drop,tail]; rfl
  · rw [← List.drop_drop,tail]; rfl

theorem scanPath (key : Word) (i slots : Nat) (width : i+slots = 9)
    (a : Word) (xs : List UInt8) (tail : q.input.drop n = xs) :
    let out := afterScan key n i a (scan slots xs)
    ∃ labels, Path q n (.scan key i a) labels out.1 out.2 ∧ labels.length ≤ slots+1 := by
  induction slots generalizing i n a xs with
  | zero =>
    have eq : i = 9 := by omega
    subst i
    cases xs with
    | nil =>
      have len := congrArg List.length tail
      rw [List.length_drop,List.length_nil] at len
      exact ⟨_,.next (.short (by omega)) .stop,by simp⟩
    | cons b rest =>
      obtain ⟨inside,byte,_⟩ := headByte tail
      rw [scan]
      by_cases zero : b = 0
      · rw [if_pos zero]
        simp only [afterScan,word,BitVec.zero_shiftLeft,BitVec.add_zero]
        exact ⟨_,.next (.tenth inside byte zero) .stop,by simp⟩
      rw [if_neg zero]
      split <;> exact ⟨_,.next (.overflow inside byte zero) .stop,by simp⟩
  | succ k ih =>
    cases xs with
    | nil =>
      have len := congrArg List.length tail
      rw [List.length_drop,List.length_nil] at len
      exact ⟨_,.next (.short (by omega)) .stop,by simp⟩
    | cons b rest =>
      obtain ⟨inside,byte,next⟩ := headByte tail
      rw [scan]
      by_cases low : b.toNat < 128
      · rw [if_pos low]
        have eq : addGroup b i a = a + (word b.toNat <<< (7*i)) := by
          rw [addGroup,VarintGet.lowGroup_eq,Nat.mod_eq_of_lt low]
        simp only [afterScan,← eq]
        exact ⟨_,.next (.terminal inside byte (by omega) low) .stop,by simp⟩
      rw [if_neg low,← carry]
      obtain ⟨ls,hp,hb⟩ := ih (i+1) (by omega) (addGroup b i a) rest next
      exact ⟨_,.next (.advance inside byte (by omega) low) hp,by simp;omega⟩

theorem readPath (key : Word) (n : Nat) :
    let out := afterScan key n 0 0 (VarintGet.reference (q.input.drop n))
    ∃ labels, Path q n (.scan key 0 0) labels out.1 out.2 ∧ labels.length ≤ 10 := by
  rw [← VarintGet.scan_eq_reference]
  exact scanPath key 0 9 rfl 0 _ rfl

def little (xs : List UInt8) := xs.foldr (fun b a => b.toNat + 256 * a) 0

theorem littleStep (x : UInt8) (xs : List UInt8) (j : Nat) (a : Word) :
    addByte x j a + (word (little xs) <<< (8*(j+1))) =
      a + (word (little (x::xs)) <<< (8*j)) := by
  apply BitVec.eq_of_toNat_eq
  have small : x.toNat < 2^64 := by have := x.toBitVec.isLt; rw [UInt8.toNat_toBitVec] at this; omega
  simp only [little,List.foldr_cons,word,addByte,BitVec.toNat_add,BitVec.toNat_setWidth,
    UInt8.toNat_toBitVec,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq,
    Nat.mod_mul_mod,Nat.mod_add_mod,Nat.add_mod_mod,Nat.mod_eq_of_lt small]
  rw [show 8*(j+1) = 8*j + 8 by omega,Nat.pow_add]
  congr 1
  simp only [Nat.add_mul,Nat.mul_assoc,show 2^8=256 by decide]
  ac_rfl

theorem fixedPath (key : Word) (w j : Nat) (a : Word) (xs : List UInt8)
    (bytes : (q.input.drop n).take xs.length = xs)
    (width : j + xs.length = w) (limit : w ≤ 8) (nonempty : xs ≠ []) :
    ∃ labels, Path q n (.fixed key w j a) labels (n + xs.length)
      (.report (scalarResult key (a + (word (little xs) <<< (8*j))) (n + xs.length))) ∧
      labels.length ≤ xs.length := by
  induction xs generalizing n j a with
  | nil => contradiction
  | cons b rest ih =>
    have split : ∃ ys, q.input.drop n = b :: ys ∧ ys.take rest.length = rest := by
      cases e : q.input.drop n <;> simp [e] at bytes
      exact ⟨_,by rw [bytes.1],bytes.2⟩
    obtain ⟨ys,first,next⟩ := split
    obtain ⟨inside,byte,eq⟩ := headByte first
    simp only [List.length_cons] at width ⊢
    rw [← littleStep]
    by_cases last : rest = []
    · subst rest
      simp only [List.length_nil] at width ⊢
      simp [little,word]
      exact ⟨_,.next (.fixedLast inside byte (by omega) (by omega)) .stop,by simp⟩
    have pos : 0 < rest.length := List.length_pos_iff.mpr last
    obtain ⟨ls,hp,hb⟩ := ih (n:=n+1) (j+1) (addByte b j a) (by rw [eq];exact next)
      (by omega) last
    rw [show n+(rest.length+1) = n+1+rest.length by omega]
    exact ⟨_,.next (.fixedMore inside byte (by omega) limit (by omega)) hp,by simp;omega⟩

def Reaches (q : Request) (n : Nat) (s : Stage) (r : Response) (fuel : Nat) :=
  ∃ labels j, Path q n s labels j (.report r) ∧ labels.length ≤ fuel

theorem prepend {s u l r fuel} (h : Step q n s l j u) (tail : Reaches q j u r fuel) :
    Reaches q n s r (fuel+1) := by
  obtain ⟨labels,pos,path,len⟩ := tail
  exact ⟨_,_,.next h path,by simp; omega⟩

theorem appendPath {s u r fuel lim labels} (h : Path q n s labels j u)
    (bound : labels.length ≤ lim) (tail : Reaches q j u r fuel) :
    Reaches q n s r (lim+fuel) := by
  obtain ⟨ls,pos,path,len⟩ := tail
  exact ⟨_,_,h.append path,by simp;omega⟩

theorem remaining (valid : Valid q) (fits : Fits q n) (x : Word) :
    word q.input.length - word n < x ↔ q.input.length - n < x.toNat := by
  have := valid.count
  unfold Fits at fits
  rw [BitVec.lt_def,BitVec.toNat_sub_of_le]
  all_goals simp [word,Nat.mod_eq_of_lt (show q.input.length < 2^64 by omega),
    Nat.mod_eq_of_lt (show n < 2^64 by omega)] <;> omega

private theorem clearZero (x : Nat) : (0 : Word) + word x = word x := by simp [word]

theorem fixedRead (key : Word) (w : Nat) (length : n+w ≤ q.input.length)
    (width : w = 4 ∨ w = 8) :
    Reaches q n (.fixed key w 0 0) (fixed key n w (q.input.drop n)) 11 := by
  have eq : ((q.input.drop n).take w).length = w := by
    rw [List.length_take,List.length_drop,Nat.min_eq_left (by omega)]
  have nonempty : (q.input.drop n).take w ≠ [] := by
    intro h
    rw [h,List.length_nil] at eq
    omega
  obtain ⟨ls,hp,hb⟩ := fixedPath (q:=q) (n:=n) key w 0 0 ((q.input.drop n).take w)
    (by rw [eq]) (by omega) (by omega) nonempty
  simp only [eq,Nat.mul_zero,BitVec.shiftLeft_zero,clearZero] at hp
  simp only [fixed,EthLib.Networking.Encoding.ByteReader.bytes,eq,if_true,
    EthLib.Base.ByteOrder.ofLE,Array.toVector, List.foldr_toArray]
  exact ⟨ls,_,hp,by omega⟩

theorem lengthLimit {xs : List UInt8} {value count : Nat}
    (h : VarintGet.reference xs = .complete value count) :
    value < 2^63 ∧ count ≤ xs.length := by
  rw [← VarintGet.scan_eq_reference] at h
  exact limit h

theorem valueRead (v : Valid q) (fits : Fits q n) (k : Word) (nz : k ≠ 0) :
    Reaches q n (.scan k 0 0) (payload k n (q.input.drop n)) 11 := by
  obtain ⟨ls,path,bound⟩ := readPath (q:=q) k n
  unfold payload
  cases e : VarintGet.reference (q.input.drop n) <;> rw [e] at path
  case complete x w =>
    have ⟨small,len⟩ := lengthLimit e
    rw [List.length_drop] at len
    unfold Fits at fits
    have ok : Fits q (n+w) := by unfold Fits;omega
    simp only [afterScan,Nat.mul_zero,BitVec.shiftLeft_zero,clearZero] at path
    apply appendPath (fuel:=1) path bound
    have check := remaining v ok (word x)
    rw [show (word x).toNat = x by simp [word,Nat.mod_eq_of_lt (show x < 2^64 by omega)]] at check
    simp only [List.length_drop]
    split
    · rename_i h
      exact ⟨_,_,.next (.integer nz h) .stop,by simp⟩
    rename_i h
    split
    · rw [show word (n+w+x) = word (n+w) + word x by rw [word,BitVec.ofNat_add]]
      exact ⟨_,_,.next (.slice nz h (mt check.mp (by omega))) .stop,by simp⟩
    exact ⟨_,_,.next (.oversize nz h (check.mpr (by omega))) .stop,by simp⟩
  all_goals exact ⟨_,_,path,by omega⟩

theorem keyRead (v : Valid q) (fits : Fits q n) (k : Word) :
    Reaches q n (.parsed 0 k) (field k n (q.input.drop n)) 12 := by
  unfold field
  dsimp only
  split
  · rename_i h
    exact ⟨_,_,.next (.zero h) .stop,by simp⟩
  rename_i ok
  have nz : k ≠ 0 := by intro h;subst k;exact ok (by decide)
  by_cases z : k &&& 7 = 0
  · rw [if_pos (Or.inl z)]
    exact prepend (.wireZero ok z) (valueRead v fits k nz)
  by_cases b : k &&& 7 = 2
  · rw [if_pos (Or.inr b)]
    exact prepend (.wireBytes ok z b) (valueRead v fits k nz)
  rw [if_neg (not_or_intro z b)]
  have check8 := remaining v fits 8
  have check4 := remaining v fits 4
  change _ ↔ _ < 8 at check8
  change _ ↔ _ < 4 at check4
  unfold Fits at fits
  split
  · rename_i h
    by_cases short : q.input.length - n < 8
    · have trunc : ((q.input.drop n).take 8).length ≠ 8 := by
        rw [List.length_take,List.length_drop]; omega
      simp only [fixed,EthLib.Networking.Encoding.ByteReader.bytes,if_neg trunc]
      exact ⟨_,_,.next (.wideShort ok z b h (check8.mpr short)) .stop,by simp⟩
    exact prepend (.wide ok z b h (mt check8.mp short)) (fixedRead k 8 (by omega) (by simp))
  rename_i h
  split
  · rename_i w
    by_cases short : q.input.length - n < 4
    · have trunc : ((q.input.drop n).take 4).length ≠ 4 := by
        rw [List.length_take,List.length_drop]; omega
      simp only [fixed,EthLib.Networking.Encoding.ByteReader.bytes,if_neg trunc]
      exact ⟨_,_,.next (.narrowShort ok z b h w (check4.mpr short)) .stop,by simp⟩
    exact prepend (.narrow ok z b h w (mt check4.mp short)) (fixedRead k 4 (by omega) (by simp))
  rename_i w
  exact ⟨_,_,.next (.unknown ok z b h w) .stop,by simp⟩

theorem reaches (v : Valid q) : Reaches q 0 .initial (reference q) 23 := by
  unfold reference
  split
  · rename_i h
    exact ⟨_,_,.next (.noInput (by rw [h];rfl)) .stop,by simp⟩
  rename_i h
  apply prepend (fuel:=22) (.enter (by simpa using h))
  obtain ⟨ls,path,bound⟩ := readPath (q:=q) 0 0
  rw [List.drop_zero] at path
  cases e : VarintGet.reference q.input <;> rw [e] at path
  case complete key width =>
    simp only [afterScan,Nat.mul_zero,BitVec.shiftLeft_zero,clearZero,Nat.zero_add] at path
    exact appendPath path bound (keyRead v (lengthLimit e).2 _)
  all_goals exact ⟨_,_,path,by omega⟩

def Sound (q : Request) : Stage → Prop
  | .report r => r.next.toNat ≤ q.input.length ∧
      (r.length ≠ 0 → r.value.toNat + r.length.toNat = r.next.toNat)
  | _ => True

theorem Step.sound {a b l} (st : Step q n a l j b) (v : Valid q) (h : Fits q n) :
    Sound q b := by
  have := v.count
  have fits := st.fits h
  unfold Fits at fits h
  have small : n < 2^64 := by omega
  have small' : j < 2^64 := by omega
  cases st <;> simp [Sound,empty,invalid,scalarResult,word] <;> try omega
  case slice k a h0 h1 h2 =>
    have lim := mt (remaining v h a).mpr h2
    simp [Nat.mod_eq_of_lt small,
      Nat.mod_eq_of_lt (show n+a.toNat < 2^64 by omega)]
    omega

theorem Path.sound {a b xs} (p : Path q n a xs j b) (v : Valid q)
    (h : Fits q n) (ok : Sound q a) : Sound q b := by
  induction p with
  | stop => exact ok
  | next st _ ih => exact ih (st.fits h) (st.sound v h)

theorem schedule (v : Valid q) : ResultValid q ∧ ∃ xs, Schedule q xs := by
  obtain ⟨labels,pos,path,len⟩ := reaches v
  exact ⟨path.sound v (Nat.zero_le _) trivial,labels,⟨pos,path⟩,len⟩

theorem wideZero (x : Byte) : x.setWidth 64 = 0#64 ↔ x = 0 := by decide +revert +kernel
theorem wideLow (x : Byte) : x.setWidth 64 < 128#64 ↔ x.toNat < 128 := by decide +revert +kernel
theorem nextIndex (k : Nat) : word (k+1) = word k+1 := by rw [word,BitVec.ofNat_add]; rfl
theorem nextShift (k : Nat) : word (7*(k+1)) = word (7*k)+7 := by
  rw [Nat.mul_add,Nat.mul_one,word,BitVec.ofNat_add]; rfl
theorem nextByte (k : Nat) : word (8*(k+1)) = word (8*k)+8 := by
  rw [Nat.mul_add,Nat.mul_one,word,BitVec.ofNat_add]; rfl

end Libp2p.PbNext
