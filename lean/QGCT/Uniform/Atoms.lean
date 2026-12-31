module

public import CslibFrontier.Computability.Complexity.Classes.P.Closure
public import CslibFrontier.Computability.Complexity.Classes.P.Finite
public import CslibFrontier.Computability.Complexity.Classes.P.Countable

/-!
# Finite observations of a uniform language

A finite list of polynomial-time languages generates a finite Boolean
algebra. A set outside P must split one of its atoms, even after an
arbitrary finite exclusion. There is no uniform bound on the lengths
of the two points furnished by this argument.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace QGCT.Uniform

open Cslib Cslib.Complexity Cslib.Encoding

variable {X : Type} {enc : X ↪ List Bool} (b : ℕ → Set X)

def Same (n : ℕ) (x y : X) : Prop := ∀ i < n, x ∈ b i ↔ y ∈ b i

def saturate (n : ℕ) (A : Set X) := {x | ∃ y ∈ A, Same b n x y}

theorem saturation (hb : ∀ i, b i ∈ P enc) (n : ℕ) (A : Set X) :
    saturate b n A ∈ P enc := by
  classical
  induction n generalizing A with
  | zero =>
    by_cases ha : A.Nonempty
    · have he : saturate b 0 A = (∅ : Set X)ᶜ := by
        obtain ⟨y,hy⟩ := ha
        ext x
        exact iff_of_true ⟨y,hy,fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩ (by simp)
      rw [he]
      exact compl_mem_P empty_mem_P
    have he : saturate b 0 A = ∅ := by
      simp [saturate,Set.not_nonempty_iff_eq_empty.mp ha]
    rw [he]
    exact empty_mem_P
  | succ n ih =>
    have he : saturate b (n+1) A =
        (b n ∩ saturate b n (A ∩ b n)) ∪ ((b n)ᶜ ∩ saturate b n (A ∩ (b n)ᶜ)) := by
      ext x
      constructor
      · rintro ⟨y,hy,hxy⟩
        have h : Same b n x y := fun i hi => hxy i (Nat.lt_succ_of_lt hi)
        by_cases hx : x ∈ b n
        · exact Or.inl ⟨hx,y,⟨hy,(hxy n (Nat.lt_succ_self _)).mp hx⟩,h⟩
        exact Or.inr ⟨hx,y,⟨hy,mt (hxy n (Nat.lt_succ_self _)).mpr hx⟩,h⟩
      rintro (⟨hx,y,⟨hy,hy'⟩,h⟩|⟨hx,y,⟨hy,hy'⟩,h⟩)
      · refine ⟨y,hy,fun i hi => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
        · exact h _ hi
        exact iff_of_true hx hy'
      · refine ⟨y,hy,fun i hi => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
        · exact h _ hi
        exact iff_of_false hx hy'
    rw [he]
    exact union_mem_P (inter_mem_P (hb _) (ih _))
      (inter_mem_P (compl_mem_P (hb _)) (ih _))

/-- A promise problem has a polynomial-time separator. -/
def Cuts (enc : X ↪ List Bool) (A B : Set X) :=
  ∃ D ∈ P enc, A ⊆ D ∧ Disjoint B D

theorem cuts_compl {A : Set X} : Cuts enc A Aᶜ ↔ A ∈ P enc := by
  constructor
  · rintro ⟨D,hd,hs,hb⟩
    have he : D = A := Set.Subset.antisymm
      (fun _ hx => by_contra fun hn => Set.disjoint_left.mp hb hn hx) hs
    rwa [← he]
  intro ha
  exact ⟨A,ha,Set.Subset.rfl,disjoint_compl_left⟩

theorem split_pair (hb : ∀ i, b i ∈ P enc) (n : ℕ) {A B : Set X} (hab : Disjoint A B)
    (ha : ¬ Cuts enc A B) {E : Set X} (he : E.Finite) :
    ∃ x y, x ∉ E ∧ y ∉ E ∧ x ∈ A ∧ y ∈ B ∧ Same b n x y := by
  classical
  by_contra! h
  apply ha
  refine ⟨(A ∩ E) ∪ (saturate b n (A \ E) \ E),
    union_mem_P (he.subset Set.inter_subset_right).mem_P
      (diff_mem_P (saturation b hb n (A \ E)) he.mem_P),?_,?_⟩
  · intro x hx
    by_cases hex : x ∈ E
    · exact Or.inl ⟨hx,hex⟩
    exact Or.inr ⟨⟨x,⟨hx,hex⟩,fun _ _ => Iff.rfl⟩,hex⟩
  apply Set.disjoint_left.mpr
  rintro x hx (⟨hxa,_⟩|⟨⟨y,⟨hy,hey⟩,hxy⟩,hex⟩)
  · exact Set.disjoint_left.mp hab hxa hx
  exact h y x hey hex hy hx (fun _ hi => (hxy _ hi).symm)

theorem split_atom (hb : ∀ i, b i ∈ P enc) (n : ℕ)
    {A : Set X} (ha : A ∉ P enc) {E : Set X} (he : E.Finite) :
    ∃ x y, x ∉ E ∧ y ∉ E ∧ x ∈ A ∧ y ∉ A ∧ Same b n x y :=
  split_pair b hb n disjoint_compl_right (mt cuts_compl.mp ha) he

end QGCT.Uniform
