module

public import QGCT.Submodular.Flow

/-!
# Cancelling the conditional normalizer

For every parent, deletion controls the mass in all its children. Pairing
in turn bounds the product of two child masses by the mass of their join
times the same normalizer. This gives a multiplicative square inequality.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace QGCT.Balance.System

variable {P : Type*} [Fintype P] {B : ℝ} (G : System P B) (root : P)

structure Mass (a : P → ℝ) : Prop where
  pos (s) : 0 < a s
  total : ∑ s, a s ≤ 8
  base : 1 ≤ a root
  down {s t} : t ∈ G.child s → a t ≤ (16*B) * a s
  up {s t} : t ∈ G.forward s → a s ≤ (16*B) * a t
  square {s t u} : t ∈ G.child s → u ∈ G.child s →
    a t * a u ≤ (16*B)^2 * (a s * a (G.merge t u))

theorem mass_exists (hB : 1 ≤ B) : ∃ a : P → ℝ, G.Mass root a := by
  let e := (Fintype.card P : ℝ)⁻¹
  have hc : 0 < (Fintype.card P : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr (⟨root⟩ : Nonempty P)
  have he : 0 < e := inv_pos.mpr hc
  obtain ⟨a, ha, ht, hr, hb⟩ := (G.isUpdate he).balance root he (mul_inv_cancel₀ hc.ne')
  have hk : 0 < 2*(8*B) := by linarith
  have h (i) : e + G.deletion a i + G.growth a i + G.pairing e a i ≤ 16*B*a i := by
    have h' := (div_le_iff₀ hk).mp (le_sub_left_of_add_le (hb i))
    simp only [flow, Pi.add_apply] at h'
    linarith only [h', mul_le_mul_of_nonneg_right hB he.le, he]
  have hd (i) := show 0 ≤ G.deletion a i from G.deletion_nonneg ha i
  have hg (i) := show 0 ≤ G.growth a i from G.growth_nonneg ha i
  have hp (i) := show 0 ≤ G.pairing e a i from G.pairing_nonneg he ha i
  have hs (i) : scale (G.child i) e a ≤ 16*B*a i := by
    change e + G.deletion a i ≤ _
    linarith only [h i, hg i, hp i]
  refine ⟨a, ?_, ht, hr, ?_, ?_, ?_⟩
  · intro i
    exact (add_pos_of_pos_of_nonneg he (div_nonneg ((G.isUpdate he).nonneg _ ha i)
      hk.le)).trans_le (hb i)
  · intro s t hst
    have hu : a t ≤ G.deletion a s := single_le_sum (f := a) (fun i _ => ha i) hst
    linarith only [hu, h s, hg s, hp s, he]
  · intro s t hst
    linarith only [G.lower_growth ha hst, h t, hd t, hp t, he]
  · intro s t u hst hsu
    let i := G.merge t u
    have hu : G.pairing e a i ≤ 16*B*a i := by linarith only [h i, hd i, hg i, he]
    have hd' := (div_le_iff₀ (scale_pos (G.child s) he ha)).mp
      ((G.lower_pairing he ha hst hsu).trans hu)
    have ho := mul_le_mul_of_nonneg_left (hs s) ((hp i).trans hu)
    change a t * a u ≤ (16*B)^2 * (a s * a i)
    linarith only [hd', ho]

end QGCT.Balance.System
