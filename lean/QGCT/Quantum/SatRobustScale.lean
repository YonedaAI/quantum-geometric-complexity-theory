module

public import QGCT.Quantum.SatRobustLabel
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Lower bounds on all blocks simultaneously at any fixed density below one eighth
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Function
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.ElementDistinctness
open Cslib.Circuits.Frontier Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Quantum.SatRoute
open scoped Classical

namespace QGCT.Quantum.SatRobust

variable {d L M n : ℕ} {F : CNF ℕ}

variable {R : Type} [CommRing R]
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]

def BlockTable (u : BitString d) (N : OpenBitNetwork R (Fin L) V E) :=
  ∀ x : BitString L, Block u x →
    N.contraction x = if Prefix.sat.language.slice L x then 1 else 0

lemma network_restriction {N : OpenBitNetwork R (Fin L) V E}
    (ht : N.Trivalent) {u : BitString d} (hc : BlockTable u N)
    (hL : L = width d + M) (hm : M < width d) :
    ∃ D : OpenBitNetwork R (Fin M) V E, D.toMultigraph = N.toMultigraph ∧
      D.Trivalent ∧ D.volume ≤ N.volume ∧ UnitTable D := by
  obtain ⟨e,p,hp⟩ := restrictions u hL hm
  obtain ⟨D,hg,_,hd,hv,he⟩ := N.exists_pin ht e p
  refine ⟨D,hg,hd,hv,fun x hx => ?_⟩
  rw [he,hc _ (hp x hx).1,(hp x hx).2]

variable {σ : Signature} {B : Interpretation σ Bool} {C : Circuit σ L 1}

def Correct (u : BitString d) (C : Circuit σ L 1) (B : Interpretation σ Bool) :=
  ∀ x, Block u x → C.eval B x 0 = Prefix.sat.language.slice L x

/-- One lower threshold for all prefixes and circuit bases. This
holds even if the circuit and all its truth tables depend on u. -/
theorem block_cost (hard : TaggedPermutationHard R) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ M : ℕ in atTop,
      ∀ {d L : ℕ} (u : BitString d), L = width d + M → M < width d →
        ∀ {σ : Signature} (B : Interpretation σ Bool) (C : Circuit σ L 1),
          C.FanInAtMost 2 → Correct u C B →
            coefficient a * M * (Real.logb 2 M)^a < ((2*L + 8*C.size + 5 : ℕ) : ℝ) := by
  obtain ⟨a,ha,hh⟩ := network_transfer hard
  refine ⟨a,ha,?_⟩
  filter_upwards [hh] with M ht d L u hL hm σ B C hf hc
  obtain ⟨V,E,hv,he,hd,N,hN,hg,hw⟩ := Compiler.exists_trivalent_openBitNetwork C B R hf
  have hu : BlockTable u N := fun x hx => by rw [hw,hc x hx]
  obtain ⟨D,_,hD,hs,hr⟩ := network_restriction hN hu hL hm
  exact (ht V E D hD hr).trans_le (Nat.cast_le.mpr (D.size_le_volume.trans (hs.trans hg)))

variable {δ a : ℝ}

def fraction (δ : ℝ) := (1-8*δ)/2

lemma fraction_pos (hδ : δ < 1/8) : 0 < fraction δ := by unfold fraction;linarith

/-- A single long unit can carry almost one index bit per eight
encoded bits while leaving a constant fraction of the input free. -/
theorem split_lengths (hl : 1/16 ≤ δ) (hu : δ < 1/8) (t : ℕ) :
    ∀ᶠ L : ℕ in atTop, ∃ M : ℕ,
      L = width ⌊δ*L⌋₊ + M ∧ M < width ⌊δ*L⌋₊ ∧ t ≤ M ∧
      fraction δ * L ≤ M ∧ L ≤ M^2 := by
  have hp := fraction_pos hu
  have ht : Tendsto (fun L : ℕ => fraction δ * L) atTop atTop :=
    Tendsto.const_mul_atTop hp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop 43),ht.eventually (eventually_ge_atTop (t:ℝ)),
    ht.eventually (eventually_ge_atTop (1 / fraction δ))] with L h43 ht' hi
  let d := ⌊δ*L⌋₊
  have hd : 0 < δ := by linarith
  have hlo : (d:ℝ) ≤ δ*L := Nat.floor_le (by positivity)
  have hhi : δ*L < (d:ℝ)+1 := Nat.lt_floor_add_one _
  have hs : (width d : ℝ) + fraction δ * L ≤ L := by
    unfold width
    push_cast
    unfold fraction at h43 ⊢
    linarith only [hlo,h43]
  have hw : width d ≤ L := by
    exact_mod_cast ((le_add_of_nonneg_right (by positivity : 0 ≤ fraction δ * L)).trans hs)
  obtain ⟨M,he⟩ := Nat.exists_eq_add_of_le hw
  have he' : (L:ℝ) = width d + (M:ℝ) := by exact_mod_cast he
  have hm : fraction δ * L ≤ M := by linarith only [hs,he']
  refine ⟨M,he,?_,by exact_mod_cast ht'.trans hm,hm,?_⟩
  · have hb : (L:ℝ) < 2 * width d := by
      unfold width
      push_cast
      linarith only [hhi,mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) L)]
    have hj : (M:ℝ) < width d := by linarith only [hb,he']
    exact_mod_cast hj
  have hv : 1 ≤ (M:ℝ) * fraction δ := (div_le_iff₀ hp).mp (hi.trans hm)
  have hh : (L:ℝ) ≤ (M:ℝ)^2 := by
    linarith only [mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α:=ℝ) L),
      mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℝ) M)]
  exact_mod_cast hh

def rate (a δ : ℝ) := coefficient a * fraction δ / (16*(2:ℝ)^a)

lemma rate_pos (a : ℝ) (hδ : δ < 1/8) : 0 < rate a δ := by
  have h₁ := coefficient_pos a
  have h₂ := fraction_pos hδ
  unfold rate
  positivity

lemma compare (ha : 0 < a) (hL : 1 ≤ L) (hm : 1 ≤ M)
    (h₁ : fraction δ * L ≤ M) (h₂ : L ≤ M^2) :
    16 * (rate a δ * L * (Real.logb 2 L)^a) ≤ coefficient a * M * (Real.logb 2 M)^a := by
  have hl := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (by exact_mod_cast hL : (0:ℝ) < L)
    (show (L:ℝ) ≤ (M:ℝ)^2 by exact_mod_cast h₂)
  rw [Real.logb_pow] at hl
  norm_num at hl
  have hp := Real.logb_nonneg (by norm_num : (1:ℝ) < 2) (by exact_mod_cast hL : (1:ℝ) ≤ L)
  have hq := Real.logb_nonneg (by norm_num : (1:ℝ) < 2) (by exact_mod_cast hm : (1:ℝ) ≤ M)
  have hh := Real.rpow_le_rpow hp hl ha.le
  rw [Real.mul_rpow (by norm_num) hq] at hh
  have hv := mul_le_mul h₁ hh (Real.rpow_nonneg hp _) (by positivity)
  unfold rate
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hv (coefficient_pos a).le]

lemma absorb (ha : 0 < a) (hu : δ < 1/8) :
    ∀ᶠ L : ℕ in atTop, 2*(L:ℝ) + 5 ≤ 8 * (rate a δ * L * (Real.logb 2 L)^a) := by
  have hp := rate_pos a hu
  have ht : Tendsto (fun L : ℕ => (Real.logb 2 L)^a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp ((Real.tendsto_logb_atTop
      (by norm_num : (1:ℝ) < 2)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 1,ht.eventually
    (eventually_ge_atTop (7 / (8 * rate a δ)))] with L hL hq
  have hh := (div_le_iff₀ (by positivity : 0 < 8 * rate a δ)).mp hq
  linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) L),
    show (1:ℝ) ≤ L by exact_mod_cast hL]

/-- At every late length an entire unit table of length M survives
inside each disjoint block. All blocks have the same size lower bound,
even when the circuit is chosen anew after learning its label. -/
theorem many_blocks (hard : TaggedPermutationHard R) :
    ∃ a : ℝ, 0 < a ∧ ∀ δ : ℝ, 1/16 ≤ δ → δ < 1/8 →
      ∀ᶠ L : ℕ in atTop, ∃ M : ℕ,
        L = width ⌊δ*L⌋₊ + M ∧ M < width ⌊δ*L⌋₊ ∧ fraction δ * L ≤ M ∧
          ∀ u : BitString ⌊δ*L⌋₊, ∀ {σ : Signature} (B : Interpretation σ Bool)
            (C : Circuit σ L 1), C.FanInAtMost 2 → Correct u C B →
              rate a δ * L * (Real.logb 2 L)^a < C.size := by
  obtain ⟨a,ha,hh⟩ := block_cost hard
  obtain ⟨t,ht⟩ := eventually_atTop.mp hh
  refine ⟨a,ha,fun δ hl hu => ?_⟩
  filter_upwards [split_lengths hl hu (max 1 t),eventually_ge_atTop 1,absorb ha hu]
    with L hs hL he
  obtain ⟨M,h,h₀,hm,h₁,h₂⟩ := hs
  refine ⟨M,h,h₀,h₁,?_⟩
  intro u σ B C hf hc
  obtain ⟨hp,hq⟩ := max_le_iff.mp hm
  have hr := ht M hq u h h₀ B C hf hc
  push_cast at hr
  linarith only [hr,he,compare ha hL hp h₁ h₂]

end QGCT.Quantum.SatRobust
