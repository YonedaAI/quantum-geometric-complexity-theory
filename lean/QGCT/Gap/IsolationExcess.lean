module

public import QGCT.Gap.IsolationForks

/-!
# Excess needed to display one block

The ambient network can contain unused exterior inputs.
Only the seven designated inputs are charged. Projecting
to the block gives four units of excess, even on the
one-block promise.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {D : BitString n → Prop} {P : Scheme D} {f x y z : Wire n}
  {e : Vertex ⊕ Fin r ≃ Fin n} {R : BitString r → Prop}
  {i j l h : Vertex} {p q : Row} {s t a b : BitString r}

variable {B : First P f e}

theorem degree_budget (P : Scheme D) (f : Wire n) (U V : Finset (Wire n))
    (h : V ⊆ U) (hp : ∀ x ∈ V, x ≠ f → (P.users x).Nonempty) :
    (∑ x ∈ U, P.excess x) + V.card ≤ (∑ x ∈ U, P.degree x) + 1 := by
  have hs (x : Wire n) (_ : x ∈ U) :
      P.excess x + (if x ∈ V then 1 else 0) ≤ P.degree x + if x = f then 1 else 0 := by
    by_cases he : x = f
    · simp only [ite_eq_left he,Net.excess]
      split <;> omega
    rw [ite_eq_right he]
    by_cases hv : x ∈ V
    · have hd : 0 < P.degree x := card_pos.mpr (hp x hv he)
      rw [ite_eq_left hv]
      unfold Net.excess
      omega
    rw [ite_eq_right hv]
    exact Nat.add_le_add_right (Nat.sub_le _ _) _
  have hh := sum_le_sum hs
  have hv : U.filter (· ∈ V) = V := by
    ext x
    exact mem_filter.trans (and_iff_right_of_imp fun hx => h hx)
  rw [sum_add_distrib,sum_add_distrib,← card_filter,hv] at hh
  have hl : (∑ x ∈ U, if x = f then 1 else 0) ≤ 1 := by simp; split <;> decide
  omega

def letters (e : Vertex ⊕ Fin r ≃ Fin n) :=
  univ.image (fun i => source (e (.inl i)))

theorem letter_count (e : Vertex ⊕ Fin r ≃ Fin n) : (letters e).card = 7 := by
  rw [letters,card_image_of_injective]
  · exact card_univ.trans (Fintype.card_fin _)
  exact fun i j h => Sum.inl.inj (e.injective (injective h))

theorem letter_base (e : Vertex ⊕ Fin r ≃ Fin n) : letters e ⊆ base n := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact mem_base.mpr ⟨_,rfl⟩

theorem letter_user (ht : P.Trimmed f) (hf : Shows e R f)
    (hx : x ∈ letters e ∪ P.gates) (hn : x ≠ f) : (P.users x).Nonempty := by
  rcases mem_union.mp hx with hh|hg
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hh
    exact hf.users ht i
  obtain ⟨z,hz,ha⟩ := ht.used _ hg hn
  exact ⟨z,Net.mem_users.mpr ⟨hz,ha⟩⟩

theorem ambient_budget (ht : P.Trimmed f) (hf : Shows e R f) :
    (∑ x ∈ P.all, P.excess x) + 7 ≤ P.gates.card + 1 := by
  have h : letters e ∪ P.gates ⊆ P.all := union_subset_union (letter_base e) Finset.Subset.rfl
  have hd : Disjoint (letters e) P.gates := disjoint_left.mpr
    (fun x hx hg => P.fresh _ hg (letter_base e hx))
  have hh := degree_budget P f _ _ h (fun _ hx => letter_user ht hf hx)
  rw [Net.total_degrees,card_union_of_disjoint hd,letter_count] at hh
  omega

def showSlice (e : Vertex ⊕ Fin r ≃ Fin n) : Slice n 7 where
  map p := install e p (ground r)
  dark := Favored 3
  zero := favored_zero _
  free i := e (.inl i)
  inputs := by
    intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    cases j with
    | inl j => exact Or.inr ⟨j,rfl,by simp⟩
    | inr j => exact Or.inl ⟨false,by simp [ground]⟩

theorem shown_excess (ht : P.Trimmed f) (hf : Shows e R f) :
    4 ≤ ∑ x ∈ liveSet (showSlice e) P, P.excess x := by
  have hh : f ∘ (showSlice e).map = seven := funext (hf.eq _ hf.starting)
  have hd (s) (hs : (showSlice e).dark s) : f ((showSlice e).map s) = false :=
    (congrFun hh s).trans hs.1
  have ha : ∃ s, f ((showSlice e).map s) = true :=
    ⟨pair 6 3,(congrFun hh _).trans (by decide)⟩
  obtain ⟨g,hg,Q,hQ,hb⟩ := detector _ ht hd ha
  rw [hh] at hg
  have hp := promise_lower 3 (by decide) _ hg _ hQ
  have hc := charges (showSlice e) P
  omega

theorem shown_ten (ht : P.Trimmed f) (hf : Shows e R f) : 10 ≤ P.gates.card := by
  have h := shown_excess ht hf
  have hc := live_cold (showSlice e) P
  have hb := ambient_budget ht hf
  omega

end QGCT.Gap.PairTests.Isolation
