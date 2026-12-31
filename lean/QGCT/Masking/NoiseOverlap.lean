module

public import QGCT.Masking.NoisePatchPrice

/-!
# Exact polynomial threshold for mere overlap of translated samples

Without any assumption on either reference, positive overlap through
order D forces a translate up to polynomial edits precisely when the
order is at least the cube size divided by a polynomial. This same
condition exactly characterizes universal polynomial transfer.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter

namespace Noise

variable {n d : ℕ} {f g : BooleanFunction n} {D : ℕ → ℕ} {F G : Tables}

theorem Common.tv_lt (h : Common f g d) {S : Finset (BitString n)} (hs : #S ≤ d) :
    tv f g S < 1 := by
  let xs := fun i => (S.equivFin.symm i).val
  obtain ⟨a,b,hh⟩ := h _ hs xs
  have he (x) (hx : x ∈ S) : translates f a x = translates g b x := by
    simpa [xs,translates] using hh (S.equivFin ⟨x,hx⟩)
  let A : Finset (BitString n) := univ.erase a
  have hv : variation (translates f) (translates g) S ≤ 2*(#A:ℤ) := by
    apply coupling (Equiv.swap a b)
    intro z hz x hx
    have hy : z = a := by simpa [A] using hz
    rw [hy,Equiv.swap_apply_left]
    exact he x hx
  have hc : #A < 2^n := (card_erase_lt_of_mem (mem_univ a)).trans_eq (by simp [BitString])
  rw [tv,div_lt_one (by positivity : (0:ℝ) < 2*2^n)]
  apply (Int.cast_le (R := ℝ) |>.mpr hv).trans_lt
  exact_mod_cast Nat.mul_lt_mul_of_pos_left hc (by decide : 0 < 2)

theorem common_iff : Common f g d ↔ ∀ S, #S ≤ d → tv f g S < 1 := by
  constructor
  · exact fun h _ hs => h.tv_lt hs
  intro h m hm xs
  let S := univ.image xs
  have hs : #S ≤ d := card_image_le.trans (by simpa using hm)
  have hh := h S hs
  rw [tv,div_lt_iff₀ (by positivity : (0:ℝ) < 2 * 2^n),one_mul] at hh
  have hc : variation (translates f) (translates g) S < 2 * Fintype.card (BitString n) := by
    simp only [BitString,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    exact_mod_cast hh
  obtain ⟨a,b,hab⟩ := overlap hc
  refine ⟨a,b,fun i => ?_⟩
  have hi : xs i ∈ S := mem_image_of_mem _ (mem_univ i)
  simpa only [sample,clip_apply _ hi,translates] using congrFun hab (xs i)

def NearTranslate (F G : Tables) : Prop :=
  ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ ∀ᶠ n in atTop,
    ∃ a, edits (F n) (translates (G n) a) ≤ p n

theorem NearTranslate.bounds (h : NearTranslate F G) :
    ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ ∀ᶠ n in atTop,
      size (F n) ≤ size (G n) + p n ∧ batchSize (F n) ≤ batchSize (G n) + p n := by
  obtain ⟨q,hq,hh⟩ := h
  refine ⟨fun n => n + q n * (2*n+2) + 10,by fun_prop,?_⟩
  filter_upwards [hh] with n hn
  obtain ⟨a,ha⟩ := hn
  obtain ⟨h₁,h₂⟩ := aligned_cost (F n) (G n) a
  have hu := Nat.mul_le_mul_right (2*n+2) ha
  constructor <;> omega

theorem NearTranslate.symm (h : NearTranslate F G) : NearTranslate G F := by
  obtain ⟨p,hp,hh⟩ := h
  refine ⟨p,hp,?_⟩
  filter_upwards [hh] with n hn
  obtain ⟨a,ha⟩ := hn
  refine ⟨a,le_trans (le_of_eq ?_) ha⟩
  unfold edits
  apply card_equiv (Rigidity.translate a)
  intro x
  rw [mem_filter,mem_filter]
  simp [translates,shift_twice,ne_comm]

theorem NearTranslate.comparable (h : NearTranslate F G) : Comparable F G := by
  obtain ⟨p,hp,hh⟩ := h.bounds
  obtain ⟨q,hq,hg⟩ := h.symm.bounds
  refine ⟨⟨fun hf => ?_,fun hu => ?_⟩,⟨fun hf => ?_,fun hu => ?_⟩⟩
  · exact (show PolynomiallyBounded (fun n => size (F n) + q n) by fun_prop).mono
      (hg.mono fun _ hv => hv.1)
  · exact (show PolynomiallyBounded (fun n => size (G n) + p n) by fun_prop).mono
      (hh.mono fun _ hv => hv.1)
  · exact (show PolynomiallyBounded (fun n => batchSize (F n) + q n) by fun_prop).mono
      (hg.mono fun _ hv => hv.2)
  exact (show PolynomiallyBounded (fun n => batchSize (G n) + p n) by fun_prop).mono
    (hh.mono fun _ hv => hv.2)

theorem Precision.nearTranslate (hd : Precision D (fun _ => 1))
    (h : ∀ᶠ n in atTop, Common (F n) (G n) (D n)) : NearTranslate F G := by
  obtain ⟨p,hp,hh⟩ := hd
  refine ⟨fun n => 2 * (2*n+1) * p n,by fun_prop,?_⟩
  filter_upwards [hh,h] with n hn hc
  obtain ⟨v,hv⟩ := hc.few_edits
  rw [one_mul] at hn
  have he : 2^n ≤ D n * p n := by exact_mod_cast hn
  have hu : 0 < D n := Nat.pos_of_ne_zero fun hz => by
    rw [hz,zero_mul] at he
    exact (by positivity : 0 < 2^n).not_ge he
  refine ⟨v,Nat.le_of_mul_le_mul_left (hv.trans ?_) hu⟩
  exact (Nat.mul_le_mul_left _ he).trans_eq (by ring)

theorem common_necessary (G : Tables)
    (h : ∀ F : Tables, (∀ᶠ n in atTop, Common (F n) (G n) (D n)) →
      PolynomiallyBounded (fun n => batchSize (F n))) : Precision D (fun _ => 1) := by
  have he : Admissible (fun _ => 1/8) := Eventually.of_forall fun _ => by norm_num
  obtain ⟨F,hf,ht⟩ := ball_test G D he
  have hs := ht (h F (hf.mono fun n hn => TVClose.common
    (d := D n) (fun S hS => hn.2.1 S (by omega)) (by norm_num)))
  obtain ⟨p,hp,hh⟩ := (sparseScale_iff he).mp hs
  refine ⟨fun n => 8*p n,by fun_prop,?_⟩
  filter_upwards [hh] with n hn
  push_cast
  linarith [hn.2]

theorem common_preserves_iff (D : ℕ → ℕ) :
    Preserves (fun n f g => Common f g (D n)) ↔ Precision D (fun _ => 1) := by
  have hs : PolynomiallyBounded (fun n => size (emptyTable n)) := FewRows.empty.near.poly
  constructor
  · intro h
    exact common_necessary emptyTable (fun F hf => (h F _ hf).2.mpr (batch_poly_of_size hs))
  exact fun hd _ _ hf => (hd.nearTranslate hf).comparable

theorem common_patches_iff (D : ℕ → ℕ) :
    (∀ F G : Tables, (∀ᶠ n in atTop, Common (F n) (G n) (D n)) → NearTranslate F G) ↔
      Precision D (fun _ => 1) :=
  ⟨fun h => (common_preserves_iff D).mp fun F G hf => (h F G hf).comparable,
    fun hd _ _ => hd.nearTranslate⟩

end Noise

end QGCT.Masking
