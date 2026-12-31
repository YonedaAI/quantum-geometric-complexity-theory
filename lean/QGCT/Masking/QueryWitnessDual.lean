module

public import QGCT.Masking.QueryWitnessGram

/-!
# Duality for a one-sided query witness at a fixed point

The opposite forbidden class consists of all other points off the
original class. Multiplication by the full parity exchanges low and
high Fourier degrees, turning a linear span dependence into a witness
for the opposite problem.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Langlands.Arithmetic
open scoped Classical

namespace Coherent.Witness

open Fingerprint

variable {n t r : ℕ} {F : Finset (BooleanFunction n)} {x : BooleanFunction n}
    {p : BooleanFunction n → ℂ}

def opposite (F : Finset (BooleanFunction n)) (x : BooleanFunction n) :=
  univ.filter fun f => f ≠ x ∧ f ∉ F

theorem expansion_full (p : BooleanFunction n → ℂ) : Expansion (2^n) p :=
  Expansion.supported _ univ (by simp [BitString]) fun f g h =>
    congrArg p (funext fun i => h i (mem_univ _))

theorem expansion_of_high_zero
    (hz : ∀ S : Finset (BitString n), t < #S → Fourier p S = 0) : Expansion t p := by
  let c := (2:ℂ)^Fintype.card (BitString n)
  have he (f : BooleanFunction n) :
      (∑ S ∈ masks n t, Fourier p S * character f S) * c⁻¹ = p f := by
    have hm : masks n t ⊆ masks n (2^n) := by
      intro S hS
      exact mem_filter.mpr ⟨(mem_filter.mp hS).1,(card_le_univ S).trans_eq (Moments.rows n)⟩
    rw [sum_subset hm (by
      intro S hS h'
      rw [hz S (lt_of_not_ge (fun h => h' (mem_filter.mpr ⟨(mem_filter.mp hS).1,h⟩))),zero_mul])]
    unfold character
    rw [(expansion_full p).invert f]
    unfold c
    field_simp
  have ha : Expansion t (fun f => ∑ S ∈ masks n t, Fourier p S * character f S) := by
    simp_rw [← sum_coe_sort (masks n t)]
    apply Expansion.sum
    intro S
    apply Expansion.supported _ S.val (mem_filter.mp S.property).2
    intro f g h
    exact congrArg (Fourier p S.val * ·)
      (prod_congr rfl fun i hi => congrArg phaseSign (h i hi))
  exact (funext he) ▸ (ha.mul (Expansion.const 0 c⁻¹))

theorem parity_swap (f : BooleanFunction n) (S : Finset (BitString n)) :
    character f univ * character f S = character f Sᶜ := by
  have hh : character f Sᶜ * character f S = character f univ :=
    prod_sdiff (subset_univ _)
  rw [← hh,mul_assoc,← sq,show character f S ^ 2 = 1 from walsh_sq _ _,mul_one]

def residual (c : F → ℂ) (x f : BooleanFunction n) : ℂ :=
  (if f = x then 1 else 0) - ∑ j : F, if f = j.val then c j else 0

theorem dual_expansion {c : F → ℂ}
    (hc : ∑ j : F, c j • column t j.val = column t x)
    (ht : 2^n ≤ t+r+1) :
    Expansion r (fun f => residual c x f * character f univ) := by
  apply expansion_of_high_zero
  intro S hS
  have hi : (Sᶜ : Finset (BitString n)) ∈ masks n t := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (subset_univ _),?_⟩
    rw [card_compl,Moments.rows]
    omega
  have hh := congrFun hc ⟨Sᶜ,hi⟩
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,column] at hh
  change ∑ f, residual c x f * character f univ * character f S = 0
  simp only [mul_assoc,parity_swap,residual,sub_mul,sum_sub_distrib,sum_mul]
  rw [sum_comm (f := fun f j => (if f = j.val then c j else 0) * character f Sᶜ)]
  simpa [ite_mul] using sub_eq_zero.mpr hh.symm

theorem reflected (hx : x ∉ F) (ht : 2^n ≤ t+r+1) (h : ¬ Possible F x t) :
    Possible (opposite F x) x r := by
  rw [possible_iff_outside,not_not,space,Submodule.mem_span_range_iff_exists_fun] at h
  obtain ⟨c,hc⟩ := h
  apply polynomial_possible (dual_expansion hc ht)
  have he (f) (hf : f ∉ F) : residual c x f = if f = x then 1 else 0 := by
    rw [residual,sum_eq_zero,sub_zero]
    exact fun j _ => ite_eq_right (fun h : f = j.val => hf (h.symm ▸ j.property))
  refine ⟨?_,fun f hf => ?_⟩
  · dsimp only
    rw [he x hx,ite_eq_left rfl,one_mul]
    intro h
    have hh : character x univ ^ 2 = 1 := walsh_sq _ _
    simp [h] at hh
  dsimp only
  rw [he _ (mem_filter.mp hf).2.2,ite_eq_right (mem_filter.mp hf).2.1,zero_mul]

theorem exclusive (h : Possible F x t) (h' : Possible (opposite F x) x r) : 2^n ≤ t+r := by
  obtain ⟨p,hp,hx,hf⟩ := h.polynomial
  obtain ⟨u,hu,hy,hg⟩ := h'.polynomial
  by_contra! htr
  have he := (hp.mul hu).vanishes univ (by rwa [card_univ,Moments.rows])
  rw [Fourier,sum_eq_single_of_mem x (mem_univ x)] at he
  · have hn : character x univ ≠ 0 := by
      intro h
      have hh : character x univ ^ 2 = 1 := walsh_sq _ _
      simp [h] at hh
    exact mul_ne_zero (mul_ne_zero hx hy) hn he
  intro f _ hne
  by_cases hF : f ∈ F
  · rw [hf _ hF,zero_mul,zero_mul]
  rw [hg _ (mem_filter.mpr ⟨mem_univ _,hne,hF⟩),mul_zero,zero_mul]

theorem alternative (hx : x ∉ F) (ht : t+r+1 = 2^n) :
    Possible F x t ↔ ¬ Possible (opposite F x) x r :=
  ⟨fun h h' => (show t+r < 2^n by omega).not_ge (exclusive h h'),
    fun h => by_contra fun hh => h (reflected hx ht.ge hh)⟩

end Coherent.Witness

end QGCT.Masking
