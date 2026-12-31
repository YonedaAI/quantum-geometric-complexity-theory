module

public import QGCT.Masking.QueryBitCompletion
public import QGCT.Masking.QueryCylinder

/-!
# Nearly complete classical certificates for every low input

The truth-table predicate may merely imply the low side of the cutoff.
Each positive input forces all but a vanishing fraction of the bits
into every certificate when order is sublinear and list length is
polynomial. On the high side the original list suffices at the target.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum QGCT.Moments Cslib.QueryComplexity Filter Asymptotics
open scoped Classical

namespace Coherent.Binary

open Table

variable {n N m t k : ℕ} (e : BitString n ≃ Fin N) {z : Fin m → BitString n}
    {u : BooleanFunction n} {α : ℝ} {R : BooleanFunction N}

def low (D : Probe n m) (t : ℕ) : BooleanFunction N :=
  fun x => decide (D.Below ((Table.encode e).symm x) t)

@[simp] theorem low_iff (D : Probe n m) (g : BooleanFunction n) :
    low e D t (Table.encode e g) = true ↔ D.Below g t := by simp [low]

theorem forces_low (hR : ∀ g, R (Table.encode e g) = true → (labelled u z).Below g t)
    {x : BitString N} (hx : R x = true) (hm : 0 < m) (ha : 0 ≤ α)
    (ht : (m:ℝ)^2 ≤ 2*2^n*α^(2*t)) :
    (1-α)*2^n < certificateComplexityAt R x := by
  obtain ⟨S,hS,hc⟩ := exists_isCertificate_card_eq R x
  by_contra! hn
  have hs : (#(S.image e.symm):ℝ) + α*2^n ≤ 2^n := by
    rw [card_image_of_injective _ e.symm.injective,hc]
    linarith only [hn]
  obtain ⟨f,hf,hg⟩ := complete_high u ((Table.encode e).symm x) z hm ha hs ht
  apply hg
  apply hR
  rw [hS _ (by
    intro i hi
    change f (e.symm i) = x i
    rw [hf _ (mem_image_of_mem _ hi)]
    simp [Table.encode]),hx]

theorem certifier_cost (hR : ∀ g, R (Table.encode e g) = true → (labelled u z).Below g t)
    (hx : ∃ x, R x = true) (hm : 0 < m) (ha : 0 ≤ α)
    (ht : (m:ℝ)^2 ≤ 2*2^n*α^(2*t)) :
    (1-α)*2^n < 1 + (size R:ℝ) := by
  obtain ⟨x,hx⟩ := hx
  have hu : certificateComplexityAt R x ≤ 1 + size R :=
    (certificateComplexityAt_le_certificateComplexity R x).trans
      (certificateComplexity_le_one_add_complexity R)
  exact (forces_low e hR hx hm ha ht).trans_le (by exact_mod_cast hu)

theorem forces_natural (hR : ∀ g, R (Table.encode e g) = true → (labelled u z).Below g t)
    {x : BitString N} (hx : R x = true) (hm : 0 < m)
    (hk : 0 < k) (ht : m^2 * k^(2*t) ≤ 2^(n+1)) :
    (k-1)*2^n < k*certificateComplexityAt R x := by
  have hp : (0:ℝ) < k := by positivity
  have h' : (m:ℝ)^2 ≤ 2*2^n*((k:ℝ)⁻¹)^(2*t) := by
    rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm (2:ℝ),← pow_succ]
    exact_mod_cast ht
  have hh := mul_lt_mul_of_pos_left (forces_low e hR hx hm (inv_nonneg.mpr hp.le) h') hp
  rw [← mul_assoc,mul_sub,mul_one,mul_inv_cancel₀ hp.ne'] at hh
  apply (Nat.cast_lt (α := ℝ)).mp
  rw [Nat.cast_mul,Nat.cast_sub hk]
  simpa only [Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_mul] using hh

theorem high_of_labels (u g : BooleanFunction n) (z : Fin m → BitString n)
    (h : ∀ i, g (z i) = u (z i)) : ¬ (labelled u z).Below g t := by
  have he : labelled u z = labelled g z := by
    unfold labelled
    congr 1
    exact funext fun i => (h i).symm
  rw [he]
  exact labelled_high _ _

theorem high_certificate (u : BooleanFunction n) (z : Fin m → BitString n) (t : ℕ) :
    certificateComplexityAt (low e (labelled u z) t) (Table.encode e u) ≤ m := by
  let S := univ.image (fun i : Fin m => e (z i))
  have h : IsCertificate (low e (labelled u z) t) (Table.encode e u) S := by
    intro x hx
    have hx' (i) : (Table.encode e).symm x (z i) = u (z i) := by
      change x (e (z i)) = _
      rw [hx _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)]
      simp [Table.encode]
    simp [low,high_of_labels u _ z hx',labelled_high]
  exact (certificateComplexityAt_le h).trans (card_image_le.trans (by simp))

theorem high_experiment (u : BooleanFunction n) (z : Fin m → BitString n) (t : ℕ) :
    ∃ q ≤ m, ∃ E : Experiment n q, E.accept u = 1 ∧
      ∀ g, (labelled u z).Below g t → E.accept g = 0 := by
  let S := univ.image z
  obtain ⟨E,hE⟩ := cylinder_read u S
  refine ⟨#S,card_image_le.trans (by simp),E,by simp [hE,mem_cylinder],?_⟩
  intro g hg
  have hn : g ∉ cylinder u S := fun hc =>
    high_of_labels u g z (fun i => (mem_cylinder u g S).mp hc _ (mem_image_of_mem _ (mem_univ i))) hg
  exact (hE g).trans (ite_eq_right hn)

variable {T M : ℕ → ℕ}

theorem full_lower (hT : (fun n => (T n:ℝ)) =o[atTop] (fun n : ℕ => (n:ℝ)))
    (hM : PolynomiallyBounded M) (hpos : ∀ᶠ n in atTop, 0 < M n) (hk : 0 < k) :
    ∀ᶠ n in atTop, ∀ (N : ℕ) (e : BitString n ≃ Fin N) (u : BooleanFunction n)
      (z : Fin (M n) → BitString n) (R : BooleanFunction N),
      (∀ g, R (Table.encode e g) = true → (labelled u z).Below g (T n)) →
      ∀ x, R x = true → (k-1)*2^n < k*certificateComplexityAt R x := by
  filter_upwards [order_room hT hM hk,hpos] with n hn hm
  exact fun _ e _ _ _ h _ hx => forces_natural e h hx hm hk hn

end Coherent.Binary

end QGCT.Masking
