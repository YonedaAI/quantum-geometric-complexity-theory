module

public import QGCT.Catalog.SATCorrelation

/-!
# Arbitrary distributions over deterministic implementations

Each member may choose its own finite control, number of work tapes and
resource bounds. The draw is independent of the input. Both the success
criterion and the resource lower bound average over the draw and the
uniform panel. These are mixtures of ordinary deterministic machines.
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

structure Trial (d p q : ℕ) where
  k : ℕ
  Q : Type
  finite : Finite Q
  machine : MultiTapeTM k Bool Q
  T : ℕ
  S : ℕ
  answer : Point d → Bool
  run : Panel machine p q answer T S

def Trial.work (u : Trial d p q) (z : Point d) : ℝ :=
  expense u.machine p q u.T u.S z

def Trial.cap (u : Trial d p q) : ℝ :=
  ↑(costBits u.k u.Q u.T u.S * u.T : ℕ)

variable {I : Type*} [Fintype I] (w : I → ℝ) (F : I → Trial d p q)

def Law (w : I → ℝ) := (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1

def votes := ∑ i, w i * total (F i).answer

def work := ∑ i, w i * (∑ z, (F i).work z)

def mean := work w F / population d

def failure (z : Point d) := ∑ i, w i * (if (F i).answer z ≠ target z then (1:ℝ) else 0)

def accurate := 3 * (∑ z, failure w F z) ≤ population d

theorem votes_eq (hw : Law w) : votes w F = population d - 2 * ∑ z, failure w F z := by
  simp only [votes,failure, total_eq]
  rw [sum_comm (s := (univ : Finset (Point d)))]
  simp only [← mul_sum,sum_boole,mul_sub,sum_sub_distrib,← sum_mul,hw.2,one_mul,missed]
  rw [mul_sum]
  congr 1
  exact sum_congr rfl (fun i _ => by ring)

theorem from_pointwise (h : ∀ z, failure w F z ≤ 1/3) : accurate w F := by
  have hu := sum_le_card_nsmul univ _ _ (fun z _ => h z)
  rw [card_univ,nsmul_eq_mul] at hu
  unfold accurate population
  linarith

theorem correlation {j a : ℕ} (hw : Law w) (hj : 0 < j) (ha : j+2*a ≤ d) :
    (gapLength p q : ℝ)*j * (votes w F - population d/2^a) ≤ work w F := by
  have he : votes w F - population d/2^a =
      ∑ i, w i*(total (F i).answer - population d/2^a) := by
    simp only [votes,mul_sub,sum_sub_distrib,← sum_mul,hw.2,one_mul]
  rw [he,mul_sum]
  apply sum_le_sum
  intro i _
  let _ : Finite (F i).Q := (F i).finite
  have hu := (F i).run.correlation hj ha
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hu (hw.1 i)

theorem average (hw : Law w) (hd : 16 ≤ d) (hg : accurate w F) :
    (gapLength p q : ℝ) * d ≤ 8 * mean w F := by
  have hu := correlation w F hw (show 0 < d-6 by omega) (show d-6+2*3 ≤ d by omega)
  have hv : population d ≤ 3*votes w F := by
    rw [votes_eq w F hw]
    unfold accurate at hg
    linarith
  have hd' : (16:ℝ) ≤ d := by exact_mod_cast hd
  have ht : (↑(d-6) : ℝ) = (d:ℝ)-6 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hz := population_pos d
  have hf : (d : ℝ)*population d ≤ 8*(↑(d-6) : ℝ)*(votes w F - population d/2^3) := by
    rw [ht]
    nlinarith [mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (d:ℝ)-6 by linarith)]
  rw [mean,← mul_div_assoc,le_div_iff₀ hz]
  nlinarith only [hu,mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (α := ℝ) (gapLength p q))]

theorem mean_le (hw : Law w) : mean w F ≤ ∑ i, w i * (F i).cap := by
  rw [mean,div_le_iff₀ (population_pos _),sum_mul]
  apply sum_le_sum
  intro i _
  rw [mul_assoc,mul_comm (F i).cap]
  exact mul_le_mul_of_nonneg_left (expenses (F i).machine _ _ _ _ _) (hw.1 i)

end Parity

end QGCT.Catalog.Split
