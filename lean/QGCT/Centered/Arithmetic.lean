module

public import QGCT.Centered.Sum

/-!
# No gain from nonpermutation changes of basis for mixed cycles
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Centered

open Matrix Cslib
open FiniteField QGCT.GeometricComplexity QGCT.Langlands QGCT.Langlands.Arithmetic
open QGCT.Masking.Coherent.Quotients.Fusion.Parallel
open QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber

open QGCT.Transport QGCT.Refinement
variable {n j k d t : ℕ}
    {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {l : ℕ} [NeZero l] {H : Subgroup (Gal(Extension K p l / K))}
    [Fintype (Gal(Extension K p l / K) ⧸ H)] [DecidableEq (Gal(Extension K p l / K) ⧸ H)]
    (h : 2 ∣ Nat.card H)

local notation "Q" => Gal(Extension K p l / K) ⧸ H
local notation "V" => (Q → BitString n)
local notation "Index" => CosetSection H × BooleanFunction j × Gal(Extension K p l / K)
variable {F G : BitString n → BitString j}
set_option synthInstance.maxSize 1024

local notation "Γ" => Gal(Extension K p l / K)

theorem together_uniform (e : Equiv.Perm (BitString n)) (he : ∀ x, F x = G (e x)) :
    UniformTransport h F G (basisPerm ℂ (together Q e)) := by
  have hh : basisPerm ℂ (together Q e) = tensorGL (fun _ : Q => basisPerm ℂ e) := by
    apply Units.ext
    ext x y
    rw [basisPerm_val,tensorGL_val,twistedTensor_apply,basisMap_apply]
    simp only [basisPerm_val,basisMap_apply,Equiv.Perm.one_apply,prod_ite_zero,
      prod_const_one,mem_univ,forall_const,funext_iff]
    rfl
  rw [hh]
  intro s π γ
  have ht := induced_probe_transport h s e (f:=π ∘ F) (g:=π ∘ G)
    (fun x => congrArg π (he x)) γ
  dsimp only at ht
  rw [← ht,inv_mul_cancel_right]

variable (c : Clock t F G)

theorem Clock.attained :
    loss h F G = (basisMap ℂ (together Q c.move) - 1).rank := by
  have hc := counts_iff.mpr (show ∃ e : Equiv.Perm _, ∀ x, F x = G (e x) from ⟨c.move,c.link⟩)
  have hu := minimum h hc
  apply le_antisymm
  · exact hu.2 ⟨_,together_uniform h c.move c.link,by rw [basisPerm_val]⟩
  · obtain ⟨U,he,hr⟩ := hu.1
    rw [← hr]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*t from Nat.mul_pos (by decide) c.pos)
    have hl := (c.product Q).lower (K:=ℂ) (label_support h he)
    unfold Clock.weight at hl
    rw [← QGCT.Cycles.orbit_rank_general (K:=ℂ) _ _ (c.product Q).division
      (c.product Q).exact_period] at hl
    exact hl

theorem Clock.price :
    2*t * loss h F G + (Fintype.card V + c.shortCount ^ Fintype.card Q) =
      2*t * Fintype.card V := by
  rw [Clock.attained h c,← c.short_product Q]
  exact (c.product Q).optimum
end QGCT.Centered
