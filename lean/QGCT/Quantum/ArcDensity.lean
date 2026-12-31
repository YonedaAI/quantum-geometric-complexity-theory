module

public import QGCT.Quantum.ArcSymmetry
import Mathlib.Tactic.Linarith

/-!
# Exact averaging over arbitrary nondiagonal arc regions

For a family of inputs D, a vertex relabeling puts at least the
density of D times the size of a target region into that region.
For the elimination rectangle this gives a factor four with a
lower-order correction.
-/

@[expose] public section

noncomputable section

open Finset Equiv Cslib QGCT.BooleanSemantics

namespace QGCT.Quantum.Backbone

variable {m k : ℕ} {B D : Finset (Fin (m*m))}

private def countHits (B : Finset (Fin (m*m))) (i : Fin (m*m)) :=
  (univ.filter fun ρ : Perm (Fin m) => relabel ρ i ∈ B).card

private lemma countHits_le (B : Finset (Fin (m*m))) {i j : Fin (m*m)}
    (hi : i ∈ arcInputs m) (hj : j ∈ arcInputs m) : countHits B j ≤ countHits B i := by
  obtain ⟨⟨a,b⟩,ha,rfl⟩ := mem_image.mp hi
  obtain ⟨⟨p,q⟩,hp,rfl⟩ := mem_image.mp hj
  have hab : a ≠ b := (mem_activeArcs.mp ha).1
  have hpq : p ≠ q := (mem_activeArcs.mp hp).1
  let τ := swap a p
  have he : τ a = p := swap_apply_left _ _
  have hne : p ≠ τ b := fun h => hab (τ.injective (he.trans h))
  let ρ := swap (τ b) q * τ
  have h₁ : ρ a = p := by
    rw [show ρ = _ from rfl, Perm.mul_apply,he,swap_apply_of_ne_of_ne hne hpq]
  have h₂ : ρ b = q := swap_apply_left _ _
  apply card_le_card_of_injOn (fun σ => σ * ρ) _ (Equiv.mulRight ρ).injective.injOn
  intro σ hσ
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  simpa only [relabel_edge,Perm.mul_apply,h₁,h₂] using (mem_filter.mp hσ).2

theorem density_relabel (hd : D ⊆ arcInputs m) (hb : B ⊆ arcInputs m) :
    ∃ ρ : Perm (Fin m), D.card*B.card ≤
      (arcInputs m).card * (D.filter fun i => relabel ρ i ∈ B).card := by
  have hsum : ∑ i ∈ arcInputs m, countHits B i =
      Fintype.card (Perm (Fin m)) * B.card := by
    simp only [countHits,card_filter]
    rw [sum_comm]
    have he (ρ : Perm (Fin m)) :
        (∑ i ∈ arcInputs m, if relabel ρ i ∈ B then 1 else 0) = B.card := by
      rw [← card_filter]
      have h : (arcInputs m).filter (fun i => relabel ρ i ∈ B) = B.image (relabel ρ).symm := by
        ext i
        obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective i
        simp only [mem_filter,mem_image,Equiv.symm_apply_eq,exists_eq_right,relabel_edge]
        refine and_iff_right_of_imp (fun h => ?_)
        obtain ⟨⟨p,q⟩,hp,he⟩ := mem_image.mp (hb h)
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (finProdFinEquiv.injective he)
        exact mem_image.mpr ⟨(a,b),mem_activeArcs.mpr
          ⟨fun e => (mem_activeArcs.mp hp).1 (congrArg ρ e),mem_univ _⟩,rfl⟩
      rw [h,card_image_of_injective _ (relabel ρ).symm.injective]
    simp only [he,sum_const,card_univ,smul_eq_mul]
  have h (i) (hi : i ∈ D) : Fintype.card (Perm (Fin m)) * B.card ≤
      (arcInputs m).card * countHits B i := by
    rw [← hsum]
    simpa only [smul_eq_mul] using sum_le_card_nsmul _ _ (countHits B i)
      (fun _ hj => countHits_le B (hd hi) hj)
  have hh := sum_le_sum h
  simp only [countHits,← mul_sum,card_filter] at hh
  rw [sum_comm] at hh
  have h' : (∑ _ : Perm (Fin m), D.card*B.card) ≤
      ∑ ρ : Perm (Fin m), (arcInputs m).card * (D.filter fun i => relabel ρ i ∈ B).card := by
    simpa only [sum_const,card_univ,smul_eq_mul,Nat.mul_left_comm D.card,
      card_filter,← mul_sum] using hh
  obtain ⟨ρ,_,hρ⟩ := exists_le_of_sum_le univ_nonempty h'
  exact ⟨ρ,hρ⟩

theorem sharp_rectangle (hm : 60*k+50 ≤ m) :
    m*m ≤ 4 * (rectangle m k).card + (12*k+9)*m := by
  let a : Fin m := ⟨3*(2*k)+4,by omega⟩
  let b : Fin m := ⟨m/2,by omega⟩
  have he : rectangle m k = (Ico a b ×ˢ Ici b).image finProdFinEquiv := by
    unfold rectangle
    congr 2
    · ext i; simp [a,b,Fin.le_def,Fin.lt_def]
    · ext i; simp [b,Fin.le_def]
  rw [he,card_image_of_injective _ finProdFinEquiv.injective,card_product,Fin.card_Ico,Fin.card_Ici]
  dsimp [a,b]
  have h₁ : m ≤ 2*(m/2 - (3*(2*k)+4))+(12*k+9) := by omega
  have h₂ : m ≤ 2*(m-m/2) := by omega
  linarith only [Nat.mul_le_mul_right m h₁,Nat.mul_le_mul_left (m/2 - (3*(2*k)+4)) h₂]

theorem sharp_candidates (hm : 60*k+50 ≤ m) (hd : D ⊆ arcInputs m) :
    ∃ ρ : Perm (Fin m), D.card ≤
      4 * (D.filter fun i => relabel ρ i ∈ rectangle m k).card + (12*k+9)*m := by
  have hb : rectangle m k ⊆ arcInputs m := by
    intro i hi
    obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨_,ha,hb⟩ := mem_rectangle.mp hi
    exact mem_image.mpr ⟨(a,b),mem_activeArcs.mpr
      ⟨fun e => (ha.trans_le hb).ne (congrArg Fin.val e),mem_univ _⟩,rfl⟩
  obtain ⟨ρ,hρ⟩ := density_relabel hd hb
  have hx : (arcInputs m).card ≤ m*m := (card_le_univ _).trans_eq (Fintype.card_fin _)
  have hpos : 0 < m := by omega
  refine ⟨ρ,Nat.le_of_mul_le_mul_left ?_ (Nat.mul_pos hpos hpos)⟩
  have h₁ := hρ.trans (Nat.mul_le_mul_right _ hx)
  have h₂ := Nat.mul_le_mul_left ((12*k+9)*m) ((card_le_card hd).trans hx)
  linarith only [h₁,h₂,Nat.mul_le_mul_left D.card (sharp_rectangle hm)]

end QGCT.Quantum.Backbone
