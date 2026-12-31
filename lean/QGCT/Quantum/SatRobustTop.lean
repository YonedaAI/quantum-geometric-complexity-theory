module

public import QGCT.Quantum.SatRobustScale

/-!
# Exponential error count for small circuits on the canonical unit-clause promise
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

variable {σ : Signature} {B : Interpretation σ Bool} {C : Circuit σ L 1}
variable {R : Type} [CommRing R]

def wrong (C : Circuit σ L 1) (B : Interpretation σ Bool) : Finset (BitString L) :=
  univ.filter fun x => Valid x ∧ C.eval B x 0 ≠ Prefix.sat.language.slice L x

def decoded (C : Circuit σ L 1) (B : Interpretation σ Bool) : Finset (CNF ℕ) :=
  (wrong C B).image fun x => cnfDecoder.decode (List.ofFn x)

lemma decoded_injective {x y : BitString L} (hx : Valid x) (hy : Valid y)
    (he : cnfDecoder.decode (List.ofFn x) = cnfDecoder.decode (List.ofFn y)) : x = y := by
  obtain ⟨F,hf,_⟩ := hx
  obtain ⟨G,hg,_⟩ := hy
  rw [hf,hg,cnfDecoder.decode_enc,cnfDecoder.decode_enc] at he
  exact List.ofFn_injective (hf.trans ((congrArg encCNF he).trans hg.symm))

lemma decoded_card (C : Circuit σ L 1) (B : Interpretation σ Bool) :
    (decoded C B).card = (wrong C B).card :=
  card_image_of_injOn fun _ hx _ hy =>
    decoded_injective (mem_filter.mp hx).2.1 (mem_filter.mp hy).2.1

/-- Different mistakes can be told apart even by their sets of
occurring variables. None of these sets includes another. -/
def Separated (C : Circuit σ L 1) (B : Interpretation σ Bool) (d : ℕ) :=
  ∃ e : BitString d ↪ BitString L, (∀ u, e u ∈ wrong C B ∧ Block u (e u)) ∧
    ∀ u v, support (e u) ⊆ support (e v) → u = v

lemma separated (hL : L = width d + M) (hm : M < width d)
    (hc : ∀ u : BitString d, ¬Correct u C B) : Separated C B d := by
  have hh (u : BitString d) : ∃ x, Block u x ∧
      C.eval B x 0 ≠ Prefix.sat.language.slice L x := by
    by_contra! he
    exact hc u he
  choose e he using hh
  have hi : Injective e := by
    intro u v huv
    exact (he u).1.disjoint (huv.symm ▸ (he v).1)
  refine ⟨⟨e,hi⟩,fun u => ⟨mem_filter.mpr ⟨mem_univ _,(he u).1.valid,(he u).2⟩,
    (he u).1⟩,fun u v => ?_⟩
  exact (he u).1.incomparable (he v).1 hL hm

lemma Separated.count (hs : Separated C B d) : 2^d ≤ (wrong C B).card := by
  obtain ⟨e,he,_⟩ := hs
  have hc := card_le_card_of_injOn e
    (show Set.MapsTo e ↑(univ : Finset (BitString d)) ↑(wrong C B) from
      fun i _ => (he i).1) e.injective.injOn
  simpa [BitString,Fintype.card_fun] using hc

/-- Exponentially many distinct mistakes at every sufficiently
large length. The exponent a does not depend on the chosen density.
The mistakes are canonical unit CNFs with incomparable supports. -/
theorem robust (hard : TaggedPermutationHard R) :
    ∃ a : ℝ, 0 < a ∧ ∀ δ : ℝ, 1/16 ≤ δ → δ < 1/8 →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℕ in atTop,
        ∀ {σ : Signature} (B : Interpretation σ Bool) (C : Circuit σ L 1),
          C.FanInAtMost 2 → (C.size : ℝ) ≤ c * L * (Real.logb 2 L)^a →
            Separated C B ⌊δ*L⌋₊ ∧ 2^⌊δ*L⌋₊ ≤ (wrong C B).card ∧
              2^⌊δ*L⌋₊ ≤ (decoded C B).card := by
  obtain ⟨a,ha,hh⟩ := many_blocks hard
  refine ⟨a,ha,fun δ hl hu => ⟨_,rate_pos a hu,?_⟩⟩
  filter_upwards [hh δ hl hu] with L h σ B C hf hc
  obtain ⟨M,hL,hm,_,ht⟩ := h
  have hs := separated (C:=C) (B:=B) hL hm (fun u hu => hc.not_gt (ht u B C hf hu))
  exact ⟨hs,hs.count,by rw [decoded_card]; exact hs.count⟩

theorem sat_errors (hard : TaggedPermutationHard (ZMod 2)) :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ ∀ᶠ L : ℕ in atTop,
      ∀ {σ : Signature} (B : Interpretation σ Bool) (C : Circuit σ L 1),
        C.FanInAtMost 2 → (C.size : ℝ) ≤ c * L * (Real.logb 2 L)^a →
          2^⌊(L:ℝ)/9⌋₊ ≤ (wrong C B).card ∧ 2^⌊(L:ℝ)/9⌋₊ ≤ (decoded C B).card := by
  obtain ⟨a,ha,hh⟩ := robust hard
  obtain ⟨c,hc,ht⟩ := hh (1/9) (by norm_num) (by norm_num)
  refine ⟨a,c,ha,hc,?_⟩
  filter_upwards [ht] with L h σ B C hf hs
  simpa only [one_div,inv_mul_eq_div] using (h B C hf hs).2

end QGCT.Quantum.SatRobust
