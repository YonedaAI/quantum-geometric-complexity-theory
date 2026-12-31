module

public import QGCT.Circle.Cut
public import QGCT.Marked.Finite

/-!
# Uniform additive loss for finite mixtures

Every fixed mixture of r distinct rates in the open unit disk, with
a nonzero coefficient at some nonzero rate, costs at least 2L−2r+2
dimensions at all sufficiently large horizons. For positive mixtures
on [0,1) the 2L upper bound holds at every positive horizon.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset

namespace QGCT.Circle


open Filter QGCT.Marked

variable {r d : ℕ} {x p : Fin r → ℂ} {a : ℂ} {f : Fin d → ℂ} {u : ℕ → ℂ}

theorem Isolates.price (hf : Isolates f u a) (hd' : 0 < d) (ha : a ≠ 0) (hr : ‖a‖ < 1) :
    ∀ᶠ L : ℕ in atTop, ∀ {W : Type*} [Fintype W] [DecidableEq W] {q : ℕ}
      {U : Matrix W W ℂ} {v : W → ℂ} {m : ℕ → ℝ}, Matches U v m L →
      0 < q → U ^ q = 1 → (∀ i, i ≤ L → (m i : ℂ) = u i) →
        2*L + 2 ≤ Fintype.card W + d := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (robust ha hr (offsets f u))
  filter_upwards [eventually_ge_atTop (N+2*d)] with L hL
  intro W _ _ q U v m hv hq hu hm
  obtain ⟨n,hn,hd,z,hz,hzq,hw⟩ := window hv hq hu
  by_contra! h
  let s := L-(d-1)
  refine hN s (by unfold s; omega) n (by unfold s; omega) z hz q hq hzq ?_
  exact hw.corrected hm (by unfold s; omega) (by unfold s; omega) hf ha

theorem mixture_lower (hi : Function.Injective x) (hx : ∀ i, ‖x i‖ < 1)
    (hp : ∃ i, p i ≠ 0 ∧ x i ≠ 0) :
    ∀ᶠ L : ℕ in atTop, ∀ {W : Type*} [Fintype W] [DecidableEq W] {q : ℕ}
      {U : Matrix W W ℂ} {v : W → ℂ} {m : ℕ → ℝ}, Matches U v m L →
      0 < q → U ^ q = 1 → (∀ t, t ≤ L → (m t : ℂ) = output x p t) →
        2*L + 2 ≤ Fintype.card W + 2*r := by
  obtain ⟨i,hi',hi₀⟩ := hp
  obtain ⟨_,hf⟩ := isolates hi hx i hi'
  exact hf.price (Nat.mul_pos (by decide) (Fin.pos i)) hi₀ (hx i)

theorem mixture_price {a c : Fin r → ℝ} (hi : Function.Injective a) (ha : ∀ i, 0 ≤ a i)
    (ha' : ∀ i, a i < 1) (hc : ∀ i, 0 ≤ c i) (hs : ∑ i, c i = 1)
    (h : ∃ i, 0 < c i ∧ 0 < a i) :
    ∀ᶠ L : ℕ in atTop,
      let D := dimensions (fun t => ∑ i, c i * a i ^ t) L
      2*L ∈ D ∧ ∀ d ∈ D, 2*L + 2 ≤ d + 2*r := by
  let x := fun i => (a i : ℂ)
  let p := fun i => (c i : ℂ)
  have hx : Function.Injective x := Complex.ofReal_injective.comp hi
  have hr (i) : ‖x i‖ < 1 := by simpa [x,Real.norm_eq_abs,abs_of_nonneg (ha i)] using ha' i
  obtain ⟨i,ci,ai⟩ := h
  have hp : ∃ j, p j ≠ 0 ∧ x j ≠ 0 :=
    ⟨i,Complex.ofReal_ne_zero.mpr ci.ne',Complex.ofReal_ne_zero.mpr ai.ne'⟩
  filter_upwards [mixture_lower hx hr hp,eventually_gt_atTop 0] with L hl hL
  refine ⟨finite_clock hc ha ha' hs hL,?_⟩
  rintro _ ⟨W,hW,hd,U,v,rfl,hv,q,hq,hu⟩
  exact hl hv hq hu (fun t _ => by simp [output,p,x])

end QGCT.Circle
