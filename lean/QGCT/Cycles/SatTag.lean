module

public import QGCT.Prefix.Table

/-!
# A one-bit parity extension of the fixed SAT verifier

One exceptional witness changes the existential decision. Both descriptions
use exactly one witness bit per input bit. Removing the parity tag is a
uniform polynomial-time many-one reduction from the original SAT language.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace PrefixGeometry
open Cslib Cslib.Encoding Cslib.Complexity Cslib.Circuits.Boolean
open Turing.MultiTapeTM QGCT.Prefix

def parityBit (x : List Bool) : Bool := x.foldl Bool.xor false

def fullWitness (w : List Bool) : Bool := w.foldl (· && ·) true

open ComputableInPolyTime in
theorem fold_computable (f : Bool → Bool → Bool) (b : Bool) :
    ComputableInPolyTime (fun w => w.foldl f b) encBits encBool := by
  exact foldl' (encA := encBool) (step := f) .id' (.const b)
    (.of_finite _) (PolyBounded.const 1) (fun _ _ _ => le_rfl)

theorem parity_computable : ComputableInPolyTime parityBit encBits encBool :=
  fold_computable _ _

theorem full_computable : ComputableInPolyTime fullWitness encBits encBool :=
  fold_computable _ _

theorem parity_cons (b : Bool) (x : List Bool) :
    parityBit (b :: x) = (b ^^ parityBit x) := by
  have h (s t : Bool) (w : List Bool) :
      w.foldl Bool.xor (s ^^ t) = (s ^^ w.foldl Bool.xor t) := by
    induction w generalizing t with
    | nil => rfl
    | cons a w ih => simp only [List.foldl_cons, Bool.xor_assoc, ih]
  simpa [parityBit] using h b false x

theorem full_iff (w : List Bool) : fullWitness w = true ↔ ∀ b ∈ w, b = true := by
  have h (s : Bool) (l : List Bool) :
      l.foldl (· && ·) s = true ↔ s = true ∧ (∀ b ∈ l, b = true) := by
    induction l generalizing s with
    | nil => simp
    | cons a l ih => simp [ih, and_assoc]
  simpa [fullWitness] using h true w

def taggedCheck (flip : Bool) (p : List Bool × List Bool) : Bool :=
  if p.2.headD false then parityBit p.1 ^^ (flip && fullWitness p.2)
  else sat.check (p.1.drop 1, p.2.drop 1)

open ComputableInPolyTime in
theorem tagged_computable (flip : Bool) :
    ComputableInPolyTime (taggedCheck flip) (encProd encBits encBits) encBool := by
  have hf := ComputableInPolyTime.fst encBits encBits
  have hs := ComputableInPolyTime.snd encBits encBits
  exact ite' ((headD (encA := encBool) false).comp hs)
    (bool_xor.comp ((parity_computable.comp hf).prod
      (bool_and.comp ((ComputableInPolyTime.const flip).prod (full_computable.comp hs)))))
    (sat.efficient.comp ((bitsDropWithInput hf (.const 1)).prod
      (bitsDropWithInput hs (.const 1))))

def tagged (flip : Bool) : Description where
  length := Polynomial.X
  check := taggedCheck flip
  efficient := tagged_computable flip

def tag (x : List Bool) : List Bool := parityBit x :: x

theorem tag_computable : ComputableInPolyTime tag encBits encBits := by
  unfold tag
  have := parity_computable
  fun_prop

theorem parity_tag (x : List Bool) : parityBit (tag x) = false := by
  simp [tag, parity_cons]

theorem tagged_length (flip : Bool) (n : ℕ) :
    (tagged flip).length.eval n = n := Polynomial.eval_X

theorem tag_mem_iff (x : List Bool) :
    tag x ∈ (tagged false).language ↔ x ∈ sat.language := by
  rw [Description.accepts, Description.accepts, tagged_length, sat_length, Polynomial.eval_X]
  constructor
  · rintro ⟨w,hw,h⟩
    change taggedCheck false (tag x,w) = true at h
    simp only [taggedCheck, parity_tag, Bool.false_and, Bool.xor_false] at h
    split at h
    · contradiction
    exact ⟨w.drop 1, by simp [hw,tag], h⟩
  rintro ⟨w,hw,h⟩
  exact ⟨false :: w, by simp [hw,tag], h⟩

theorem reduction :
    PolyTimeReducible encBits encBits sat.language (tagged false).language :=
  ⟨tag, tag_computable, fun x => (tag_mem_iff x).symm⟩

theorem tagged_complete : NPComplete encBits (tagged false).language := by
  have hc : NPComplete encBits sat.language := by rw [sat_language]; exact complete
  exact ⟨Description.in_NP _, hc.2.trans reduction⟩

theorem empty_sat : sat.check ([], []) = true := by
  have he : cnfDecoder.decode [] = [] := by
    change (frames []).map _ = []
    rw [frames_nil]
    rfl
  rw [sat_check, he]
  rfl

theorem switched_language : (tagged true).language = Set.univ := by
  refine Set.eq_univ_of_forall (fun x => ?_)
  change x ∈ (tagged true).language
  rw [Description.accepts, tagged_length]
  match x with
  | [] => exact ⟨[], rfl, empty_sat⟩
  | [_] => exact ⟨[false], rfl, empty_sat⟩
  | a :: b :: l =>
    cases h : parityBit (a :: b :: l)
    · let w := List.replicate (a :: b :: l).length true
      have hw : fullWitness w = true := (full_iff w).mpr (by simp [w])
      have ht : w.headD false = true := by simp [w, List.replicate_succ]
      refine ⟨w, List.length_replicate, ?_⟩
      change taggedCheck true (_,w) = true
      simp only [taggedCheck, ht, h, hw, ite_true]
      rfl
    · let w := true :: false :: List.replicate l.length false
      have hw : fullWitness w = false := by
        rw [Bool.eq_false_iff, ne_eq, full_iff]
        simp [w]
      refine ⟨w, by simp [w], ?_⟩
      change taggedCheck true (_,w) = true
      simp only [taggedCheck, hw, h, show w.headD false = true from rfl, ite_true]
      rfl

theorem switched_easy : (tagged true).language ∈ P encBits := by
  rw [switched_language]
  exact ⟨fun _ => true, .const true, fun _ => by simp⟩

open Filter

theorem tagged_rank (K : Type*) [Field K] :
    Tendsto (fun i => (grid (tagged false) i i K).rank) atTop atTop ↔
      Tendsto (fun i => (grid sat i i K).rank) atTop atTop := by
  rw [rank_limit, rank_limit, sat_language]
  exact not_congr (tagged_complete.mem_P_iff_mem_P complete)

theorem switched_bounded : ∃ B : ℕ, ∀ (K : Type) [Field K] (c m : ℕ),
    (grid (tagged true) c m K).rank ≤ B := by
  obtain ⟨b,hb⟩ := (cutoff_bounded _).mpr switched_easy
  refine ⟨b+1, fun K _ c m => ?_⟩
  rw [grid_rank, ← Finset.card_range (b+1)]
  apply Finset.card_le_card
  intro a ha
  obtain ⟨j,_,rfl⟩ := ((mem_seen _ _ _).mp ha).1
  exact mem_range.mpr (Nat.lt_succ_of_le (hb (Set.mem_range_self j)))

end PrefixGeometry

end QGCT.Cycles
