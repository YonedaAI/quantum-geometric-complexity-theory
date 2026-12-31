module

public import QGCT.Uniform.Classification

/-!
# An exact oscillation criterion for real readings

If every rational superlevel set is decidable, the universal unitary
detects the least oscillation attainable by a finite list of P-tests.
The unitary need not know which rational cut is used in the argument.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Complexity Cslib.Encoding Filter Turing.MultiTapeTM Set

namespace QGCT.Uniform.Reading

def EffectiveCuts (f : Reading) : Prop :=
  ∀ q : ℚ, IsDecidable {x | (q : ℝ) < f.value x} encBits

def Oscillation (f : Reading) (b : ℕ → Set Word) (n : ℕ) (a : ℝ) : Prop :=
  ∀ x y, Same b n x y → f.value x - f.value y ≤ a

variable (f : Reading) (U : Universal) (b : ℕ → Set Word) {a : ℝ}

theorem separated_cuts (hf : f.EffectiveCuts) {p q : ℚ}
    (h : essential (f.commutator U.pair) < (q:ℝ) - p) :
    Cuts encBits {x | (q:ℝ) < f.value x} {x | (p:ℝ) < f.value x}ᶜ := by
  have h₀ := essential_nonneg (f.commutator U.pair)
  have hd : Disjoint {x | (q:ℝ) < f.value x} {x | (p:ℝ) < f.value x}ᶜ := by
    refine Set.disjoint_left.mpr fun x (hx : (q:ℝ) < f.value x) h' => ?_
    exact h' (show (p:ℝ) < f.value x by linarith)
  by_contra hn
  have hc := U.crossing _ _ (hf q) (hf p).compl hd hn
  obtain ⟨n,⟨hx,hy⟩,hh⟩ := (hc.often.and_eventually
    (f.pairs_of_essential_lt U.pair h)).exists
  change (q:ℝ) < f.value (U.pair (n,false)) at hx
  change ¬ (p:ℝ) < f.value (U.pair (n,true)) at hy
  linarith only [hx,hy,(abs_lt.mp hh).2]

theorem finite_of_cuts {r : ℝ} (hb : P encBits = Set.range b)
    (cut : ∀ p q : ℚ, r < (q : ℝ)-p →
      Cuts encBits {x | (q:ℝ) < f.value x} {x | (p:ℝ) < f.value x}ᶜ)
    (ha : r < a) :
    ∃ n, f.Oscillation b n a := by
  by_contra! h
  unfold Oscillation at h
  push Not at h
  choose x y hs hxy using h
  obtain ⟨l,_,φ,hφ,hlim⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).tendsto_subseq
    (x := fun n => f.value (y n)) (fun _ => ⟨f.lo _,f.hi _⟩)
  obtain ⟨p,hp,hp'⟩ := exists_rat_btwn
    (show l < l + a - r by linarith)
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn
    (show (p:ℝ) + r < l + a by linarith)
  obtain ⟨D,hd,h₁,h₂⟩ := cut p q
    (show r < (q:ℝ)-p by linarith)
  rw [hb] at hd
  obtain ⟨i,rfl⟩ := hd
  obtain ⟨n,hl,hu,hi⟩ := ((hlim.eventually_const_lt
    (show (q:ℝ) - a < l by linarith)).and
      ((hlim.eventually_lt_const hp).and (hφ.tendsto_atTop.eventually (eventually_gt_atTop i)))).exists
  change (q:ℝ) - a < f.value (y (φ n)) at hl
  have hx : x (φ n) ∈ b i := h₁ (show (q:ℝ) < f.value (x (φ n)) by
    linarith only [hl,hxy (φ n)])
  exact Set.disjoint_left.mp h₂ (show y (φ n) ∈ {x | (p:ℝ) < f.value x}ᶜ from
    not_lt_of_ge hu.le) ((hs (φ n) i hi).mp hx)

theorem finite_oscillation (hb : P encBits = Set.range b) (hf : f.EffectiveCuts)
    (ha : essential (f.commutator U.pair) < a) :
    ∃ n, f.Oscillation b n a :=
  f.finite_of_cuts b hb (fun _ _ => f.separated_cuts U hf) ha

theorem eventual_atoms (hb : ∀ i, b i ∈ P encBits) (n : ℕ) :
    ∀ᶠ j in atTop, Same b n (U.pair (j,false)) (U.pair (j,true)) := by
  change ∀ᶠ j in atTop, ∀ i ∈ Set.Iio n, U.pair (j,false) ∈ b i ↔ U.pair (j,true) ∈ b i
  exact (eventually_all_finite (Set.finite_Iio n)).mpr fun i _ => U.quiet _ (hb i)

theorem essential_of_oscillation (hb : ∀ i, b i ∈ P encBits) {n : ℕ}
    (h : f.Oscillation b n a) : essential (f.commutator U.pair) ≤ a := by
  have ha := h [] [] (fun _ _ => Iff.rfl)
  refine f.essential_le_of_pairs _ (by simpa using ha) ?_
  filter_upwards [eventual_atoms U b hb n] with j hj
  exact abs_sub_le_iff.mpr ⟨h _ _ hj,h _ _ (fun i hi => (hj i hi).symm)⟩

end QGCT.Uniform.Reading
