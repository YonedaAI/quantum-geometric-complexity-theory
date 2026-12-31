module

public import QGCT.NameGrowth.Base
public import QGCT.Quantum.SatEntropyDecoder

/-!
# The exact cost of supporting a set of names on arbitrary raw words

The decoder closes a final incomplete frame at each level. Positive
names can use this twice inside a unit clause and once more at the
end of the word. Zero may share the final clause with a positive
name. A clause containing only zero still requires a nonempty payload.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Quantum.SatEntropy
open scoped Classical

namespace QGCT.NameGrowth

namespace Raw

abbrev Word := List Bool

def readName (w : Word) := ofBits (undelimit w)

def clauseNames (w : Word) := (frames w).map readName

def support (w : Word) := ((frames w).map clauseNames).flatten.toFinset

lemma support_eq (w : Word) : names (cnfDecoder.decode w) = support w := by
  simp [names,CNF.vars,cnfDecoder,Decoder.list,Decoder.pair,Decoder.nat,List.map_flatten,
    Function.comp_def,support]
  rfl

lemma complete : ∀ {w : Word}, dropDelimited w ≠ [] →
    2*(undelimit w).length + 1 + (dropDelimited w).length ≤ w.length
  | [], h => False.elim (h rfl)
  | [true], h => False.elim (h rfl)
  | false :: _, _ => by simp [Nat.add_comm]
  | true :: b :: w, h => by
    have ih := complete (w:=w) h
    simp
    omega

lemma cost_union (S T : Finset ℕ) : cost 1 (S ∪ T) ≤ cost 1 S + cost 1 T := by
  unfold cost
  exact (Nat.le_add_right _ _).trans_eq sum_union_inter

lemma cost_insert (v : ℕ) (S : Finset ℕ) :
    cost 1 (insert v S) ≤ 8*v.size+1 + cost 1 S := by
  by_cases hv : v ∈ S
  · rw [insert_eq_of_mem hv]
    exact Nat.le_add_left _ _
  rw [cost,sum_insert hv]
  exact le_rfl

/-- The presence of zero saves a unit in this estimate. If the clause
has more than one literal, the first complete separator already pays it. -/
lemma clause_cost (w : Word) :
    cost 1 (clauseNames w).toFinset ≤ 2*w.length+1 ∧
    (0 ∈ (clauseNames w).toFinset → cost 1 (clauseNames w).toFinset ≤ 2*w.length) := by
  unfold clauseNames
  fun_induction frames w with
  | case1 => simp [cost]
  | case2 w hn ih =>
    rw [List.map_cons,List.toFinset_cons]
    have hv : (readName (undelimit w)).size * 2 ≤ (undelimit w).length := by
      simpa [name,digits,readName,Nat.mul_comm] using name_bound (undelimit w)
    by_cases he : dropDelimited w = []
    · rw [he,frames_nil,List.map_nil,List.toFinset_nil,insert_empty_eq]
      have hw := length_undelimit_add_dropDelimited_le w
      have hp := List.length_pos_of_ne_nil hn
      simp only [cost,sum_singleton,mem_singleton]
      refine ⟨by omega,fun h => ?_⟩
      rw [← h]
      simp
      omega
    have hw := complete he
    have ht := cost_insert (readName (undelimit w))
      ((frames (dropDelimited w)).map readName).toFinset
    exact ⟨by omega,fun _ => by omega⟩

lemma support_cost (w : Word) :
    cost 1 (support w) ≤ w.length+1 ∧
    (0 ∈ support w → cost 1 (support w) ≤ w.length) := by
  unfold support
  fun_induction frames w with
  | case1 => simp [cost]
  | case2 w _ ih =>
    rw [List.map_cons,List.flatten_cons,List.toFinset_append]
    obtain ⟨hh,hz⟩ := clause_cost (undelimit w)
    by_cases he : dropDelimited w = []
    · rw [he,frames_nil,List.map_nil,List.flatten_nil,List.toFinset_nil,union_empty]
      have hw := length_undelimit_add_dropDelimited_le w
      exact ⟨by omega,fun h => (hz h).trans (by omega)⟩
    have hw := complete he
    have hu := cost_union (clauseNames (undelimit w)).toFinset
      ((frames (dropDelimited w)).map clauseNames).flatten.toFinset
    refine ⟨by omega,fun h => ?_⟩
    rcases mem_union.mp h with h|h
    · have := hz h
      omega
    have := ih.2 h
    omega

/-- Use two bits per digit and leave the final frame open. -/
def bare (w : Word) : Word := w.flatMap fun b => [true,b]

lemma bare_length (w : Word) : (bare w).length = 2*w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change (true::b::bare w).length = _
    rw [List.length_cons,List.length_cons,List.length_cons,ih]
    omega

lemma bare_read (w : Word) : undelimit (bare w) = w ∧ dropDelimited (bare w) = [] := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons b w ih => exact ⟨congrArg (b :: ·) ih.1,ih.2⟩

lemma bare_ne {w : Word} (h : w ≠ []) : bare w ≠ [] := by
  intro he
  have hh := (bare_read w).1.symm
  rw [he] at hh
  exact h hh

lemma bare_frame {w : Word} (h : w ≠ []) : frames (bare w) = [w] := by
  rw [frames_of_ne_nil (bare_ne h),(bare_read w).1,(bare_read w).2,frames_nil]

def segment (v : ℕ) := bare (bare (encNat v))

lemma segment_length (v : ℕ) : (segment v).length = 4*v.size := by
  rw [segment,bare_length,bare_length,Encoding.encNat_apply,Nat.size_eq_bits_len]
  omega

lemma digits_ne {v : ℕ} (hv : v ≠ 0) : encNat v ≠ [] := by
  intro he
  exact hv (encNat.injective (show encNat v = encNat 0 from he))

lemma segment_ne {v : ℕ} (hv : v ≠ 0) : segment v ≠ [] :=
  bare_ne (bare_ne (digits_ne hv))

lemma read_segment {v : ℕ} (hv : v ≠ 0) : clauseNames (segment v) = [v] := by
  rw [clauseNames,segment,bare_frame (bare_ne (digits_ne hv)),List.map_singleton,readName,
    (bare_read _).1]
  exact congrArg (fun a => [a]) (Decoder.nat.decode_enc v)

lemma add_zero (w : Word) : clauseNames (false :: w) = 0 :: clauseNames w := by
  rw [clauseNames,frames_of_ne_nil (by simp)]
  rfl

lemma end_frame {w : Word} (hw : w ≠ []) :
    support (bare w) = (clauseNames w).toFinset := by
  rw [support,bare_frame hw]
  simp

lemma prepend (w x : Word) :
    support (delimit w ++ x) = (clauseNames w).toFinset ∪ support x := by
  rw [support,frames_delimit_append,List.map_cons,List.flatten_cons,List.toFinset_append]
  rfl

lemma empty_clause (x : Word) : support (false :: x) = support x := by
  change support (delimit [] ++ x) = _
  rw [prepend]
  simp [clauseNames]

lemma prefix_names (T : Finset ℕ) (ht : 0 ∉ T) (x : Word) :
    ∃ w, support w = T ∪ support x ∧ w.length = cost 1 T + x.length := by
  induction T using Finset.induction_on with
  | empty => exact ⟨x,by simp,by simp [cost]⟩
  | @insert v T hv ih =>
    have hn : v ≠ 0 := fun h => ht (by rw [h];simp)
    obtain ⟨w,hw,hl⟩ := ih (fun h => ht (mem_insert_of_mem h))
    refine ⟨delimit (segment v) ++ w,?_,?_⟩
    · rw [prepend,read_segment hn,hw]
      simp
    rw [List.length_append,length_delimit,segment_length,hl]
    unfold cost
    rw [sum_insert hv]
    omega

lemma pad (k : ℕ) (x : Word) : support (List.replicate k false ++ x) = support x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ,List.cons_append,empty_clause,ih]

lemma realize {L : ℕ} {S : Finset ℕ}
    (h : cost 1 S ≤ L+1) (hz : 0 ∈ S → cost 1 S ≤ L ∧ 2 ≤ L) :
    ∃ w, support w = S ∧ w.length ≤ L := by
  by_cases hp : ∃ v ∈ S, v ≠ 0
  · obtain ⟨v,hv,hn⟩ := hp
    by_cases h0 : 0 ∈ S
    · let T := (S.erase v).erase 0
      have ht : 0 ∉ T := notMem_erase _ _
      have he : insert 0 T = S.erase v :=
        insert_erase (mem_erase.mpr ⟨Ne.symm hn,h0⟩)
      have hf : insert v (insert 0 T) = S := by rw [he,insert_erase hv]
      have hs : support (bare (false::segment v)) = insert 0 {v} := by
        rw [end_frame (by simp),add_zero,read_segment hn]
        simp
      obtain ⟨w,hw,hl⟩ := prefix_names T ht (bare (false::segment v))
      refine ⟨w,?_,?_⟩
      · rw [hw,hs,← hf]
        ext u
        simp only [mem_union,mem_insert,mem_singleton]
        tauto
      have hh := (hz h0).1
      rw [←hf,cost,sum_insert (by rw [he];exact notMem_erase _ _),sum_insert ht,
        show Nat.size 0 = 0 from rfl] at hh
      rw [hl,bare_length,List.length_cons,segment_length,cost]
      omega
    obtain ⟨w,hw,hl⟩ := prefix_names (S.erase v)
      (fun hh => h0 (mem_of_mem_erase hh)) (bare (segment v))
    refine ⟨w,?_,?_⟩
    · rw [hw,end_frame (segment_ne hn),read_segment hn]
      simp [hv]
    have hh := h
    rw [← insert_erase hv,cost,sum_insert (notMem_erase _ _)] at hh
    rw [hl,bare_length,segment_length,cost]
    omega
  push Not at hp
  by_cases h0 : 0 ∈ S
  · have hs : S = {0} := by
      ext v
      exact ⟨fun hv => mem_singleton.mpr (hp _ hv),fun hv => (mem_singleton.mp hv).symm ▸ h0⟩
    refine ⟨bare [false],?_,(hz h0).2⟩
    rw [end_frame (by simp),add_zero,hs]
    simp [clauseNames]
  have hs : S = ∅ := eq_empty_of_forall_notMem fun v hv => h0 (hp v hv ▸ hv)
  exact ⟨[],by simp [support,hs],by simp⟩

lemma visible {L : ℕ} {S : Finset ℕ} {w : Word} (hs : support w = S)
    (hw : w.length ≤ L) : S ∈ univ.image (@keys L) := by
  let x := List.replicate (L-w.length) false ++ w
  have he : x.length = L := by simp [x,Nat.sub_add_cancel hw]
  have hh : S ∈ univ.image (@keys x.length) := by
    refine mem_image.mpr ⟨x.get,mem_univ _,?_⟩
    rw [keys,List.ofFn_get,support_eq]
    exact (pad _ _).trans hs
  exact he ▸ hh

end Raw

/-- This includes the empty set at every length, and the exceptional
one-bit input length where no name can occur. -/
theorem raw_support {L : ℕ} {S : Finset ℕ} :
    S ∈ univ.image (@keys L) ↔
      cost 1 S ≤ L+1 ∧ (0 ∈ S → cost 1 S ≤ L ∧ 2 ≤ L) := by
  constructor
  · intro hs
    obtain ⟨x,_,rfl⟩ := mem_image.mp hs
    have hh := Raw.support_cost (List.ofFn x)
    rw [List.length_ofFn,← Raw.support_eq] at hh
    refine ⟨hh.1,fun hz => ⟨hh.2 hz,?_⟩⟩
    have he := Prefix.decoded (List.ofFn x)
    have hp : 0 < (cnfDecoder.decode (List.ofFn x)).vars.length :=
      List.length_pos_of_mem (List.mem_toFinset.mp hz)
    rw [List.length_ofFn] at he
    omega
  rintro ⟨h,hz⟩
  obtain ⟨w,hw,hl⟩ := Raw.realize h hz
  exact Raw.visible hw hl

theorem raw_upper (L : ℕ) :
    QGCT.Quantum.SatEntropy.count L ≤ number 1 (L+1) :=
  card_le_card fun _ hs => mem_family.mpr (raw_support.mp hs).1

theorem raw_lower_of_two {L : ℕ} (hL : 2 ≤ L) :
    number 1 L ≤ QGCT.Quantum.SatEntropy.count L := by
  refine card_le_card fun S hs => raw_support.mpr ?_
  have hh := mem_family.mp hs
  exact ⟨hh.trans (Nat.le_succ _),fun _ => ⟨hh,hL⟩⟩

theorem raw_lower (L : ℕ) :
    number 1 (L-2) ≤ QGCT.Quantum.SatEntropy.count L := by
  refine card_le_card fun S hs => raw_support.mpr ?_
  have hh := mem_family.mp hs
  refine ⟨by omega,fun hz => ⟨by omega,?_⟩⟩
  have h0 : 8*Nat.size 0+1 ≤ cost 1 S :=
    single_le_sum (f:=fun v : ℕ => 8*v.size+1) (fun _ _ => Nat.zero_le _) hz
  omega

theorem raw_small {L : ℕ} (hL : L < 2) :
    QGCT.Quantum.SatEntropy.count L = 1 := by
  have he : univ.image (@keys L) = {∅} := by
    ext S
    rw [mem_singleton]
    constructor
    · intro hs
      obtain ⟨x,_,rfl⟩ := mem_image.mp hs
      have hh := Prefix.decoded (List.ofFn x)
      rw [List.length_ofFn] at hh
      have hv : (cnfDecoder.decode (List.ofFn x)).vars = [] :=
        List.length_eq_zero_iff.mp (by omega)
      rw [keys,names,hv,List.toFinset_nil]
    rintro rfl
    exact raw_support.mpr (by simp [cost])
  rw [QGCT.Quantum.SatEntropy.count,he,card_singleton]

/-- Once the two-bit minimum is met, precisely the sets in the next
cost layer that omit zero are gained over the unshifted budget. -/
theorem raw_count {L : ℕ} (hL : 2 ≤ L) :
    QGCT.Quantum.SatEntropy.count L = number 1 L +
      ((family 1 (L+1)).filter fun S => cost 1 S = L+1 ∧ 0 ∉ S).card := by
  let B := (family 1 (L+1)).filter fun S => cost 1 S = L+1 ∧ 0 ∉ S
  have he : univ.image (@keys L) = family 1 L ∪ B := by
    ext S
    rw [raw_support,mem_union,mem_family]
    by_cases hz : 0 ∈ S
    · simp only [B,mem_filter,mem_family,hz,not_true_eq_false,and_false,or_false,
        true_implies,hL,and_true]
      omega
    simp only [B,mem_filter,mem_family,hz,not_false_eq_true,false_implies,and_true]
    omega
  have hd : Disjoint (family 1 L) B := by
    refine disjoint_left.mpr fun S hs hb => ?_
    have hh := mem_family.mp hs
    have ht := (mem_filter.mp hb).2.1
    omega
  rw [QGCT.Quantum.SatEntropy.count,he,card_union_of_disjoint hd]
  rfl

end QGCT.NameGrowth
