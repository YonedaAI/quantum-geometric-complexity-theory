module

public import QGCT.Transfer.Phase
public import QGCT.Separation.Prices
public import CslibFrontier.Computability.Complexity.Reduction

/-!
# An exact structural transfer for NP verifiers

The only efficient input in this file is an ordinary, uniform Boolean
verifier. In particular no assumption is made that a machine can count its
witnesses, sample arbitrarily small probabilities, materialize the whole
representation, or evaluate the corresponding character.
-/

@[expose] public section
noncomputable section

namespace QGCT

open Cslib Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open Cslib.Circuits.Boolean
open TensorPricing Phase

/-- A fixed polynomial witness length and a uniform deterministic verifier. -/
structure Description where
  length : Polynomial ℕ
  check : List Bool × List Bool → Bool
  efficient : ComputableInPolyTime check (encProd encBits encBits) encBool

namespace Description

variable (D : Description)

abbrev Witness (x : List Bool) := BitString (D.length.eval x.length)

def test (x : List Bool) (w : D.Witness x) : Bool := D.check (x, List.ofFn w)

def language : Language Bool := {x | 0 < born (D.test x)}

theorem accepts (x : List Bool) : x ∈ D.language ↔
    ∃ w : List Bool, w.length = D.length.eval x.length ∧ D.check (x, w) = true := by
  change 0 < born (D.test x) ↔ _
  rw [born, Quantum.born_positive_iff]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨List.ofFn w, List.length_ofFn, hw⟩
  · rintro ⟨w, hn, hw⟩
    have aux (n : ℕ) (h : w.length = n) :
        ∃ v : BitString n, D.check (x, List.ofFn v) = true := by
      subst n
      exact ⟨w.get, by simpa using hw⟩
    exact aux _ hn

theorem in_NP : D.language ∈ NP encBits :=
  mem_NP.mpr ⟨D.length, D.check, D.efficient, D.accepts⟩

theorem mem_NP_iff (L : Language Bool) : L ∈ NP encBits ↔ ∃ D : Description, D.language = L := by
  constructor
  · intro h
    obtain ⟨p, v, hv, hL⟩ := mem_NP.mp h
    let d := Description.mk p v hv
    exact ⟨d, Set.ext fun x => (d.accepts x).trans (hL x).symm⟩
  · rintro ⟨d, rfl⟩
    exact d.in_NP

theorem number (x : List Bool) : Fintype.card (D.Witness x) = 2 ^ D.length.eval x.length := by
  simp [Witness, BitString]

def phase (x : List Bool) := Phase.representation (encode (D.test x))

def tensor (x : List Bool) := pointed (D.test x)

theorem phase_eq (x : List Bool) : (D.phase x).val = matrix (D.test x) := by
  simp [phase]

theorem mem_iff_count (x : List Bool) : x ∈ D.language ↔ 0 < count (D.test x) := by
  rw [count_pos]
  exact Quantum.born_positive_iff _

theorem mem_iff_char (x : List Bool) :
    x ∈ D.language ↔ (D.phase x).val.trace ≠ (2 : ℂ) ^ D.length.eval x.length := by
  rw [D.phase_eq, Phase.trace_eq, D.number, D.mem_iff_count]
  push_cast
  simp [Nat.pos_iff_ne_zero]

theorem mem_iff_rank (x : List Bool) : x ∈ D.language ↔ 0 < (1 - (D.phase x).val).rank := by
  rw [D.phase_eq, rank_difference, D.mem_iff_count]

theorem mem_iff_nonlocal (x : List Bool) : x ∈ D.language ↔ ¬ Carries (D.tensor x) 1 := by
  rw [D.mem_iff_count, tensor]
  constructor
  · intro h hc
    have hx := hc.lower
    rw [rank_pointed] at hx
    omega
  · intro h
    by_contra! hz
    have hc := carries_rank (pointed (D.test x))
    rw [rank_pointed, Nat.eq_zero_of_le_zero hz, zero_add] at hc
    exact h hc

theorem mem_iff_cost {E : Type*} [PseudoMetricSpace E] {a b : E} (h : 0 < dist a b)
    (x : List Bool) : x ∈ D.language ↔ 0 < twoSitePrice a b (D.tensor x) :=
  (Quantum.born_positive_iff (D.test x)).trans (price_pos_iff h _).symm

/-- A system of exact identities for each instance of the same verifier. -/
theorem structural_transfer (x : List Bool) :
    let m := D.length.eval x.length
    let r := (1 - (D.phase x).val).rank
    (2 : ℝ) ^ m * born (D.test x) = r ∧
    (D.phase x).val.trace = (2 : ℂ) ^ m - 2 * r ∧
    (∀ z : ℂ, (1 - z • (D.phase x).val).det = (1 + z)^r * (1 - z)^(2^m-r)) ∧
    IsLeast {d | Carries (D.tensor x) d} (r + 1) ∧
    (x ∈ D.language ↔ 0 < r) := by
  dsimp only
  rw [D.phase_eq, rank_difference]
  refine ⟨?_, ?_, ?_, ?_, D.mem_iff_count x⟩
  · simpa only [D.number, Nat.cast_pow, Nat.cast_ofNat] using born_mass (D.test x)
  · rw [trace_eq, D.number, Nat.cast_pow, Nat.cast_ofNat]
  · intro z
    rw [local_factor, D.number]
  · exact (Phase.transfer (D.test x)).2.2.2

/-- Separating the uniform classes requires hardness of a *Boolean threshold*
of the character for some efficiently described family. -/
theorem uniform_target : P encBits ≠ NP encBits ↔
    ∃ D : Description, {x | (D.phase x).val.trace ≠ (2 : ℂ) ^ D.length.eval x.length} ∉
      P encBits := by
  have key (d : Description) :
      {x | (d.phase x).val.trace ≠ (2 : ℂ) ^ d.length.eval x.length} = d.language :=
    Set.ext fun x => (d.mem_iff_char x).symm
  simp_rw [key]
  constructor
  · intro h
    by_contra! hn
    apply h
    refine Set.Subset.antisymm P_subset_NP fun L hL => ?_
    obtain ⟨d, rfl⟩ := (mem_NP_iff L).mp hL
    exact hn d
  · rintro ⟨d, hd⟩ he
    exact hd (he.symm ▸ d.in_NP)

/-- An equivalent formulation of the stronger nonuniform goal using the
threshold of the pointed two-site cost. -/
theorem nonuniform_target {E : Type*} [PseudoMetricSpace E] {a b : E} (h : 0 < dist a b) :
    (¬ NP encBits ⊆ PPolyOn encBits) ↔
      ∃ (D : Description) (p : Prices), ¬ PolynomiallyBounded
        (slicePrice p {x | 0 < twoSitePrice a b (D.tensor x)}) := by
  rw [← priceSeparation_iff]
  have key (d : Description) :
      {x | 0 < twoSitePrice a b (d.tensor x)} = d.language :=
    Set.ext fun x => (d.mem_iff_cost h x).symm
  simp_rw [key]
  constructor
  · rintro ⟨L, p, hL, hp⟩
    obtain ⟨d, rfl⟩ := (mem_NP_iff L).mp hL
    exact ⟨d, p, hp⟩
  · rintro ⟨d, p, hp⟩
    exact ⟨_, p, d.in_NP, hp⟩

end Description

end QGCT
