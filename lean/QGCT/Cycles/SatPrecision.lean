module

public import QGCT.Cycles.SatMinors
public import QGCT.Cycles.SatArithmetic
public import QGCT.Langlands.ArithmeticParseval

/-!
# First-coefficient precision for the SAT measurement family

All Walsh moments are unnormalized. For an extension over q elements,
strict pairwise error below 2q forces exact equality on each probe. At
the endpoint, even arbitrary auxiliary labels admit all the sparse finite
staircases. With every input-witness twist the closed ball consists exactly
of one-row edits and the center.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace PrefixGeometry
open Cslib Cslib.Encoding Cslib.Complexity Cslib.Circuits.Boolean
open Turing.MultiTapeTM QGCT.Prefix

open Switching Switching.Profiles

variable {n r : ℕ}

open FiniteField PowerSeries QGCT.Langlands QGCT.Langlands.Arithmetic

variable {k : Type*} [Field k] [Fintype k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {a : ℕ} [NeZero a] {H : Subgroup (Gal(Extension k p a / k))}
    [Fintype (Gal(Extension k p a / k) ⧸ H)] [DecidableEq (Gal(Extension k p a / k) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s t : CosetSection H)

variable {W L : Type*} [Fintype W] [DecidableEq W]

theorem moment_gap (f g : W → L → Bool) (S : Finset L)
    (hn : walshMoment f univ S ≠ walshMoment g univ S) :
    2 ≤ ‖walshMoment f univ S - walshMoment g univ S‖ := by
  rw [← trace_parityProbe, ← trace_parityProbe, Phase.trace_eq, Phase.trace_eq] at hn ⊢
  have hlt (a b : ℕ) (hab : a < b) :
      2 ≤ ‖((Fintype.card W : ℂ) - 2 * a) - ((Fintype.card W : ℂ) - 2 * b)‖ := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [show ((Fintype.card W : ℂ) - 2*a) - (Fintype.card W - 2*(↑(a+1+i) : ℂ)) =
      2 * ((i:ℂ)+1) by push_cast; ring]
    rw [show (i:ℂ)+1 = ((i+1 : ℕ) : ℂ) by push_cast; rfl]
    rw [norm_mul, Complex.norm_natCast]
    norm_num
  rcases lt_trichotomy (Phase.count (parityProbe f S)) (Phase.count (parityProbe g S))
    with he|he|he
  · exact hlt _ _ he
  · exact False.elim (hn (by rw [he]))
  rw [norm_sub_rev]
  exact hlt _ _ he

theorem coefficient_distance (f g : W → L → Bool) (S : Finset L) :
    ‖coeff 1 (wireL h s f S) - coeff 1 (wireL h t g S)‖ =
      (Nat.card k : ℝ) * ‖walshMoment f univ S - walshMoment g univ S‖ := by
  rw [coeff_one_wireL, coeff_one_wireL, ← mul_sub, norm_mul, Complex.norm_natCast]

theorem strict_readout {f g : W → L → Bool} {S : Finset L}
    (he : ‖coeff 1 (wireL h s f S) - coeff 1 (wireL h t g S)‖ < 2 * (Nat.card k : ℝ)) :
    wireL h s f S = wireL h t g S := by
  rw [wireL_eq_iff_moment]
  rw [coefficient_distance, mul_comm (2 : ℝ)] at he
  exact by_contra fun hn => he.not_ge (mul_le_mul_of_nonneg_left
    (moment_gap _ _ _ hn) (by positivity))

theorem strict_grid {D : Description} {m : ℕ} (hd : D.length = Polynomial.X)
    (he : ∀ n ≤ m, ∀ S ∈ masks n, ∀ T ⊆ insertNone S,
      ‖coeff 1 (wireL h s (readout (rows sat n)) T) -
        coeff 1 (wireL h t (readout (rows D n)) T)‖ < 2 * (Nat.card k : ℝ))
    (K : Type*) [Field K] (c : ℕ) :
    grid sat c m K = grid D c m K := by
  apply prefix_grid hd
  intro n hn S hs
  rw [matching_L_iff h s t]
  exact fun T ht => strict_readout h s t (he n hn S hs T ht)

theorem one_site_bound {f g : W → L → Bool} (x : W) (he : ∀ y, y ≠ x → f y = g y)
    (S : Finset L) :
    ‖coeff 1 (wireL h s f S) - coeff 1 (wireL h t g S)‖ ≤ 2 * (Nat.card k : ℝ) := by
  rw [coefficient_distance, walshMoment, walshMoment, ← sum_sub_distrib,
    sum_eq_single x (fun y _ hy => by rw [he y hy, sub_self]) (by simp), mul_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases sq_eq_one_iff.mp (walsh_sq (f x) S) with hf|hf <;>
    rcases sq_eq_one_iff.mp (walsh_sq (g x) S) with hg|hg <;>
    norm_num [hf, hg, show (1:ℂ) - -1 = 2 by norm_num, show (-1:ℂ) - 1 = -2 by norm_num]

/-- Auxiliary labels may be any fixed functions of the input, witness and verifier bit. -/
theorem Nearby.uniform_bound {m d : ℕ} {u : Sites} {D : Description}
    (hd : Nearby m d u D) (hn : n ≤ m+d) (A : Pair n n → Bool → L → Bool)
    (S : Finset L) :
    ‖coeff 1 (wireL h s (fun p => A p (rows sat n p.1 p.2)) S) -
      coeff 1 (wireL h t (fun p => A p (rows D n p.1 p.2)) S)‖ ≤ 2 * (Nat.card k : ℝ) := by
  apply one_site_bound h s t (u n)
  rintro ⟨x,w⟩ hw
  exact congrArg (A (x,w)) (by_contra fun hn' => hw (hd.sparse n hn x w (Ne.symm hn')).2.1)

theorem radius_iff [Fintype L] [DecidableEq L] (f g : (L → Bool) → Bool) :
    (∀ S : Finset L, ‖coeff 1 (inputL h s f S) - coeff 1 (inputL h t g S)‖ ≤
      2 * (Nat.card k : ℝ)) ↔ tableDistance f g ≤ 1 := by
  constructor
  · intro he
    obtain ⟨S,hS⟩ := exists_large_inputL_gap h s t f g
    have hb := hS.trans (pow_le_pow_left₀ (norm_nonneg _) (he S) 2)
    have hu : 0 < (Nat.card k : ℝ) := by exact_mod_cast Nat.card_pos
    have hc : 4 * (Nat.card k : ℝ)^2 * tableDistance f g ≤
        4 * (Nat.card k : ℝ)^2 * 1 := by nlinarith
    exact_mod_cast (le_of_mul_le_mul_left hc (by positivity : 0 < 4 * (Nat.card k : ℝ)^2))
  intro he S
  have hx : ∃ x : L → Bool, ∀ y, y ≠ x → f y = g y := by
    by_cases hf : f = g
    · exact ⟨fun _ => false,fun _ _ => congrFun hf _⟩
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hf
    have hc : (univ.filter fun z => f z ≠ g z).card ≤ 1 := he
    refine ⟨x,fun y hy => ?_⟩
    exact by_contra fun hn => hy (Finset.card_le_one.mp hc y (mem_filter.mpr ⟨mem_univ _,hn⟩)
      x (mem_filter.mpr ⟨mem_univ _,hx⟩))
  obtain ⟨x,hx⟩ := hx
  apply one_site_bound h s t (f := graphRow f) (g := graphRow g) x
  intro y hy
  funext i
  cases i with
  | none => exact hx y hy
  | some => rfl

def whole (D : Description) (n : ℕ) (z : (Fin n ⊕ Fin n) → Bool) :=
  rows D n (z ∘ Sum.inl) (z ∘ Sum.inr)

theorem Nearby.full_bound {m d : ℕ} {u : Sites} {D : Description}
    (hd : Nearby m d u D) (hn : n ≤ m+d) (S : Finset (Fin n ⊕ Fin n)) :
    ‖coeff 1 (inputL h s (whole sat n) S) - coeff 1 (inputL h t (whole D n) S)‖ ≤
      2 * (Nat.card k : ℝ) := by
  apply (radius_iff h s t _ _).mpr
  unfold tableDistance
  apply Finset.card_le_one.mpr
  intro x hx y hy
  have h1 := (hd.sparse _ hn _ _ (Ne.symm (mem_filter.mp hx).2)).2.1
  have h2 := (hd.sparse _ hn _ _ (Ne.symm (mem_filter.mp hy).2)).2.1
  have he := h1.trans h2.symm
  funext i
  cases i with
  | inl i => exact congrFun (congrArg Prod.fst he) i
  | inr i => exact congrFun (congrArg Prod.snd he) i

theorem finite_endpoint (m d : ℕ) :
    ∃ D : Description, Nearby m d origin D ∧ D.language ∈ P encBits ∧
      (∀ n ≤ m+d, ∀ S : Finset (Fin n ⊕ Fin n),
        ‖coeff 1 (inputL h s (whole sat n) S) - coeff 1 (inputL h t (whole D n) S)‖ ≤
          2 * (Nat.card k : ℝ)) ∧
      ∀ (c : ℕ), cutoff D (m+d) ≤ c →
        (grid D c (m+d) ℂ).rank = (grid sat c m ℂ).rank + d := by
  obtain ⟨D,hd⟩ := origin_extension m d
  exact ⟨D,hd,hd.small,fun _ hn => hd.full_bound h s t hn,fun _ hc => hd.exact_rank hc ℂ⟩

end PrefixGeometry

end QGCT.Cycles
