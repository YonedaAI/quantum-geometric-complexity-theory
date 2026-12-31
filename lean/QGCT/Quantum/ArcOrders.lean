module

public import QGCT.Quantum.ForwardDensity

/-!
# Separating two directed arcs by vertex order

A random vertex order points any fixed arc forward half of the time.
For distinct arcs the first points forward and the second backward in
at least one sixth of all orders. The latter bound includes common
tails, common heads, opposite arcs, and disjoint endpoints.
-/

@[expose] public section

noncomputable section

open Finset Equiv QGCT.BooleanSemantics

namespace QGCT.Quantum.ArcOrders

variable {m : ℕ} {a b c p q : Fin m}

abbrev Orders (m : ℕ) := Perm (Fin m)

/-- Count an event in the finite space of all vertex orders. -/
def frequency (P : Orders m → Prop) : ℕ := by
  classical
  exact (univ.filter P).card

lemma by_permutation (F G : Orders m → Prop) (τ : Orders m)
    (h : ∀ ρ, F ρ → G (ρ*τ)) : frequency F ≤ frequency G := by
  classical
  apply card_le_card_of_injOn (fun ρ => ρ*τ) _ (Equiv.mulRight τ).injective.injOn
  intro ρ hρ
  exact mem_filter.mpr ⟨mem_univ _,h _ (mem_filter.mp hρ).2⟩

lemma monotone {F G : Orders m → Prop} (h : ∀ ρ, F ρ → G ρ) : frequency F ≤ frequency G :=
  by_permutation F G 1 (by simpa)

lemma divide (F G : Orders m → Prop) :
    frequency F = frequency (fun ρ => F ρ ∧ G ρ) + frequency (fun ρ => F ρ ∧ ¬G ρ) := by
  classical
  have he : frequency (fun ρ => F ρ ∧ G ρ) = ((univ.filter F).filter G).card := by
    apply congrArg Finset.card
    ext
    simp
  have he' : frequency (fun ρ => F ρ ∧ ¬G ρ) =
      ((univ.filter F).filter fun ρ => ¬G ρ).card := by
    apply congrArg Finset.card
    ext
    simp
  rw [he,he',card_filter_add_card_filter_not]
  rfl

lemma half (h : a ≠ b) :
    Fintype.card (Orders m) ≤ 2 * frequency (fun ρ : Orders m => ρ a < ρ b) := by
  have he := divide (fun _ : Orders m => True) (fun ρ => ρ a < ρ b)
  have ht : frequency (fun _ : Orders m => True) = Fintype.card (Orders m) := by
    classical
    simp [frequency]
  simp only [ht,true_and] at he
  have hl : frequency (fun ρ : Orders m => ¬ρ a < ρ b) ≤
      frequency (fun ρ : Orders m => ρ a < ρ b) := by
    apply by_permutation _ _ (swap a b)
    intro ρ hn
    rw [Perm.mul_apply,Perm.mul_apply,swap_apply_left,swap_apply_right]
    exact lt_of_le_of_ne (le_of_not_gt hn) (ρ.injective.ne h).symm
  omega

private lemma three (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Fintype.card (Orders m) ≤
      6 * frequency (fun ρ : Orders m => ρ a < ρ b ∧ ρ b < ρ c) := by
  let F (ρ : Orders m) := ρ a < ρ b
  let G (ρ : Orders m) := ρ b < ρ c
  let H (ρ : Orders m) := ρ a < ρ c
  let T (ρ : Orders m) := F ρ ∧ G ρ
  have h₁ := divide F G
  have h₂ := divide (fun ρ => F ρ ∧ ¬G ρ) H
  have hu : frequency (fun ρ => (F ρ ∧ ¬G ρ) ∧ H ρ) ≤ frequency T := by
    apply by_permutation _ _ (swap b c)
    rintro ρ ⟨⟨_,hg⟩,hh⟩
    simp only [T,F,G,Perm.mul_apply,swap_apply_of_ne_of_ne hab hac,swap_apply_left,swap_apply_right]
    exact ⟨hh,lt_of_le_of_ne (le_of_not_gt hg) (ρ.injective.ne hbc).symm⟩
  have hv : frequency (fun ρ => (F ρ ∧ ¬G ρ) ∧ ¬H ρ) ≤ frequency T := by
    apply by_permutation _ _ (swap a c * swap b c)
    rintro ρ ⟨⟨hf,_⟩,hh⟩
    simp only [T,F,G,Perm.mul_apply,swap_apply_of_ne_of_ne hab hac,
      swap_apply_of_ne_of_ne hab.symm hbc,swap_apply_left,swap_apply_right]
    exact ⟨lt_of_le_of_ne (le_of_not_gt hh) (ρ.injective.ne hac).symm,hf⟩
  have h := half hab
  unfold T F G H at *
  omega

private lemma apart (hab : a ≠ b) (hap : a ≠ p) (haq : a ≠ q)
    (hbp : b ≠ p) (hbq : b ≠ q) :
    Fintype.card (Orders m) ≤
      6 * frequency (fun ρ : Orders m => ρ a < ρ b ∧ ¬ρ p < ρ q) := by
  have h := divide (fun ρ : Orders m => ρ a < ρ b) (fun ρ => ρ p < ρ q)
  have ht : frequency (fun ρ : Orders m => ρ a < ρ b ∧ ρ p < ρ q) ≤
      frequency (fun ρ : Orders m => ρ a < ρ b ∧ ¬ρ p < ρ q) := by
    apply by_permutation _ _ (swap p q)
    rintro ρ ⟨h,h'⟩
    simp only [Perm.mul_apply,swap_apply_of_ne_of_ne hap haq,
      swap_apply_of_ne_of_ne hbp hbq,swap_apply_left,swap_apply_right]
    exact ⟨h,h'.asymm⟩
  have := half hab
  omega

theorem separate (hab : a ≠ b) (hpq : p ≠ q) (hne : (a,b) ≠ (p,q)) :
    Fintype.card (Orders m) ≤
      6 * frequency (fun ρ : Orders m => ρ a < ρ b ∧ ¬ρ p < ρ q) := by
  by_cases hap : a = p
  · subst p
    have hbq : b ≠ q := fun h => hne (by rw [h])
    exact (three hpq.symm hbq.symm hab).trans (Nat.mul_le_mul_left _ (monotone
      fun _ h => ⟨h.2,h.1.asymm⟩))
  by_cases hbq : b = q
  · subst q
    exact (three hab hap hpq.symm).trans (Nat.mul_le_mul_left _ (monotone
      fun _ h => ⟨h.1,h.2.asymm⟩))
  by_cases hbp : b = p
  · subst p
    by_cases haq : a = q
    · subst q
      have h := (half hab).trans (Nat.mul_le_mul_left 2
        (monotone (G := fun ρ => ρ a < ρ b ∧ ¬ρ b < ρ a) fun _ h => ⟨h,h.asymm⟩))
      omega
    exact (three haq hab (Ne.symm hbq)).trans (Nat.mul_le_mul_left _ (monotone
      fun _ h => ⟨h.1.trans h.2,h.2.asymm⟩))
  by_cases haq : a = q
  · subst q
    exact (three hab hap hbp).trans (Nat.mul_le_mul_left _ (monotone
      fun _ h => ⟨h.1,(h.1.trans h.2).asymm⟩))
  exact apart hab hap haq hbp hbq

def rising (ρ : Orders m) (i : Fin (m*m)) : Prop :=
  ρ (finProdFinEquiv.symm i).1 < ρ (finProdFinEquiv.symm i).2

theorem rising_half {i : Fin (m*m)} (hi : i ∈ arcInputs m) :
    Fintype.card (Orders m) ≤ 2 * frequency (fun ρ => rising ρ i) := by
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hi
  simpa only [rising,Equiv.symm_apply_apply] using half (mem_activeArcs.mp hab).1

theorem rising_separate {i j : Fin (m*m)} (hi : i ∈ arcInputs m) (hj : j ∈ arcInputs m)
    (hne : i ≠ j) :
    Fintype.card (Orders m) ≤ 6 * frequency (fun ρ => rising ρ i ∧ ¬rising ρ j) := by
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hi
  obtain ⟨⟨p,q⟩,hpq,rfl⟩ := mem_image.mp hj
  simpa only [rising,Equiv.symm_apply_apply] using separate (mem_activeArcs.mp hab).1
    (mem_activeArcs.mp hpq).1 (fun h => hne (congrArg finProdFinEquiv h))

end QGCT.Quantum.ArcOrders
