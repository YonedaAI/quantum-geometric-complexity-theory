module

public import QGCT.Quantum.SatTraceMask

/-!
# Adaptive semantic tests on a genuine SAT slice
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatTrace

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL
open QGCT.BooleanSemantics QGCT.Quantum.Universal

open scoped Classical

variable {n k d m : ℕ} {p : Program signature n k}

variable {S T U : Block n k} {s t : Signs n k} {x y : BitString n}
    {X : Finset (BitString n)} {I : Type}

variable {A : Type} [Fintype A] {B : Type} [Fintype B]

/-- The observable feature positions may depend on the word being certified.
No linearity or independence hypothesis is imposed on the dictionary. -/
def Classified (p : Program signature n k) (S : Block n k) (r : BitString n → B)
    (f : BitString n → A → Bool) (m : ℕ) (x : BitString n) :=
  ∃ P : Finset A, P.card ≤ m ∧ ∀ y, r x = r y → matchBits (f x) (f y) P →
    Accepts p (mix S (trace p y) (trace p x))

omit [Fintype B] in
lemma one_class_bound (h : Overlap p) (b : Balanced d S) (r : BitString n → B)
    (f : BitString n → A → Bool) (b₀ : B)
    (hx : ∀ x ∈ X, Classified p S r f m x ∧ r x = b₀) :
    X.card ≤ 2^(n-d) * (small A m).card := by
  have hall (x : BitString n) : ∃ P : Finset A, P.card ≤ m ∧ (x ∈ X →
      ∀ y, r x = r y → matchBits (f x) (f y) P →
        Accepts p (mix S (trace p y) (trace p x))) := by
    by_cases he : x ∈ X
    · obtain ⟨P,hp,hu⟩ := (hx x he).1
      exact ⟨P,hp,fun _ => hu⟩
    exact ⟨∅,by simp,fun h' => (he h').elim⟩
  choose P hp hu using hall
  refine le_trans (rank_bound h b (M:=mask ℚ f P) ?_) (Nat.mul_le_mul_left _ (mask_rank ℚ f P hp))
  intro x h₁
  refine ⟨(matching_ne_zero _ _ _).mpr (fun _ _ => rfl),?_⟩
  intro y h₂ hxy
  exact hu x h₁ y ((hx x h₁).2.trans (hx y h₂).2.symm) ((matching_ne_zero _ _ _).mp hxy)

lemma classified_bound (h : Overlap p) (b : Balanced d S) (r : BitString n → B)
    (f : BitString n → A → Bool) (hx : ∀ x ∈ X, Classified p S r f m x) :
    X.card ≤ 2^(n-d) * (Fintype.card B * (small A m).card) := by
  rw [Nat.mul_left_comm,card_eq_sum_card_fiberwise (f:=r) (t:=univ) (fun _ _ => mem_univ _),
    ← card_univ,← smul_eq_mul,← sum_const]
  refine sum_le_sum fun a _ => one_class_bound h b r f a ?_
  exact fun x h => ⟨hx x (mem_filter.mp h).1,(mem_filter.mp h).2⟩

end QGCT.Quantum.SatTrace
