module

public import QGCT.Catalog.SATDistribution

/-!
# Constant-error SAT lower bounds at every sufficiently large length

One fixed finite set of genuine SAT instances defeats every low-cost
candidate having average error at most one third on it. The resource
bound also holds for arbitrary finite mixtures of implementations,
with the expected movement charge over both the seed and the input.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open _root_.Turing Finset

variable {k h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {R : Finset (Name d)}

namespace Parity

open Matrix

variable {q : ℕ}

def scale (m : ℕ) := 8192*(m.size+4)

theorem conversion_real {z : ℝ} (hm : 8*factor m ≤ m) (hg : m ≤ 2*gapLength p q)
    (hb : (gapLength p q : ℝ) * (↑(2*size m : ℕ) : ℝ) ≤ 8*z) :
    (m : ℝ)^2 ≤ (scale m : ℝ)*z := by
  obtain ⟨_,_,hu⟩ := size_bounds hm
  have hv : m*m ≤ (2*size m*factor m) * (2*gapLength p q) :=
    Nat.mul_le_mul hu.le hg
  have hw : m*m ≤ 2*factor m*(gapLength p q*(2*size m)) :=
    hv.trans_eq (by ring)
  have hw' : (m : ℝ)*m ≤ 2*(factor m : ℝ)*((gapLength p q : ℝ)*(↑(2*size m : ℕ) : ℝ)) :=
    by exact_mod_cast hw
  rw [pow_two]
  refine hw'.trans ((mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_)
  unfold factor scale
  push_cast
  ring

theorem conversion (hm : 8*factor m ≤ m) (hg : m ≤ 2*gapLength p q)
    (hb : gapLength p q * (2*size m) ≤ 8*b) :
    m^2 ≤ scale m * b := by
  have hh := conversion_real (z := b) hm hg (by exact_mod_cast hb)
  exact_mod_cast hh

theorem distribution (hm : 8*factor m ≤ m) :
    ∃ A : Finset (List Bool), A.card = 2^(4*size m) ∧
      (∀ x ∈ A, x.length = m) ∧
      ∀ L : Set (List Bool), 3*(errors L A).card ≤ A.card →
        m^2 ≤ 8192*(m.size+4)*price L m := by
  obtain ⟨p,q,he,hg⟩ := every_length hm
  refine ⟨exam (2*size m) p q,?_,fun _ hx => (exam_length hx).trans he,?_⟩
  · rw [exam_card,← pow_add]
    congr 1
    omega
  intro L hL
  have hh := price_bound (show 16 ≤ 2*size m by have := (size_bounds hm).1; omega) hL
  rw [he] at hh
  exact conversion hm hg hh

theorem average_price {I : Type*} [Fintype I] {w : I → ℝ} (hw : Law w)
    (hm : 8*factor m ≤ m) (hg : m ≤ 2*gapLength p q)
    (F : I → Trial (2*size m) p q) (hf : accurate w F) :
    (m : ℝ)^2 ≤ (scale m : ℝ) * mean w F :=
  conversion_real hm hg (average w F hw (by have := (size_bounds hm).1; omega) hf)

theorem every_mixture (hm : 8*factor m ≤ m) :
    ∃ p q, length (2*size m) p q = m ∧
      ∀ {I : Type} [Fintype I] (w : I → ℝ) (F : I → Trial (2*size m) p q),
        Law w → accurate w F →
        (m : ℝ)^2 ≤ (8192:ℝ)*(m.size+4 : ℝ) * mean w F ∧
        (m : ℝ)^2 ≤ (8192:ℝ)*(m.size+4 : ℝ) * (∑ i, w i*(F i).cap) := by
  obtain ⟨p,q,he,hg⟩ := every_length hm
  refine ⟨p,q,he,?_⟩
  intro I _ w F hw hf
  have hu := average_price hw hm hg F hf
  unfold scale at hu
  push_cast at hu
  exact ⟨hu,hu.trans (mul_le_mul_of_nonneg_left (mean_le w F hw) (by positivity))⟩

theorem pointwise {I : Type*} [Fintype I] {w : I → ℝ} (hw : Law w)
    (hm : 8*factor m ≤ m) (hg : m ≤ 2*gapLength p q)
    (F : I → Trial (2*size m) p q) (hf : ∀ z, failure w F z ≤ 1/3) :
    (m : ℝ)^2 ≤ (scale m : ℝ) * (∑ i, w i*(F i).cap) :=
  (average_price hw hm hg F (from_pointwise w F hf)).trans
    (mul_le_mul_of_nonneg_left (mean_le w F hw) (by positivity))

end Parity

end QGCT.Catalog.Split
