module

public import QGCT.Catalog.SATWitnessPower

/-!
# Short witnesses require large acceptance partitions

Every positive instance may choose a different witness. Its accepted
mass only needs to average at least one half over the cuts. On a
negative instance, every witness at every cut has acceptance at most
v. Powers of acceptance amplify this asymmetry analytically.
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

namespace Witness

open Parity

variable {r j a g q : ℕ}

variable {W I : Type} [Fintype W] [Fintype I] {v : ℝ}
  {u : W → I → Point d → ℝ}

structure Test (j : ℕ) (v : ℝ) (u : W → I → Point d → ℝ) : Prop where
  nonneg : ∀ w i z, 0 ≤ u w i z
  local_law : ∀ w i, Mixture j (u w i)
  complete : ∀ z, Parity.target z = true → ∃ w,
    (Fintype.card I : ℝ) ≤ 2*∑ i, u w i z
  sound : ∀ z, Parity.target z = false → ∀ w i, u w i z ≤ v

def mass (u : W → I → Point d → ℝ) (r : ℕ) (z : Point d) :=
  2^r * ∑ w, ∑ i, u w i z ^ r

def loss (N r : ℕ) (v : ℝ) := (N:ℝ)*(2^r*v^r)
def slack (N r a : ℕ) := (N:ℝ)*(2^r/(2:ℝ)^a)

variable (H : Test j v u)
include H

theorem Test.true_bound (r : ℕ) {z : Point d} (hz : Parity.target z = true) :
    (Fintype.card I : ℝ) ≤ mass u r z := by
  obtain ⟨w,hw⟩ := H.complete z hz
  have hs := power_mean (fun i => u w i z) (fun i => H.nonneg w i z) hw r
  rw [mass,mul_comm,← div_le_iff₀ (by positivity)]
  exact hs.trans (single_le_sum (f := fun w => ∑ i, u w i z ^ r)
    (fun w _ => sum_nonneg fun i _ => pow_nonneg (H.nonneg w i z) _) (mem_univ w))

theorem Test.false_bound (r : ℕ) {z : Point d} (hz : Parity.target z = false) :
    mass u r z ≤ Fintype.card I * loss (Fintype.card W) r v := by
  have hs := sum_le_sum (s := univ) fun w _ =>
    sum_le_sum (s := univ) fun i _ =>
      pow_le_pow_left₀ (H.nonneg w i z) (H.sound z hz w i) r
  refine (mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ) ≤ 2^r)).trans_eq ?_
  simp only [loss,sum_const,card_univ,nsmul_eq_mul]
  ring

theorem Test.point (hv : 0 ≤ v) (r : ℕ) (z : Point d) :
    Fintype.card I * yes z ≤ sign z * mass u r z + Fintype.card I * loss (Fintype.card W) r v := by
  rw [yes,sign_eq]
  cases hz : Parity.target z
  · norm_num
    linarith [H.false_bound r hz]
  norm_num
  exact (H.true_bound r hz).trans (le_add_of_nonneg_right (by unfold loss; positivity))

theorem Test.total (ha : 2*(a+j*r) ≤ d) :
    ∑ z, sign z * mass u r z ≤
      Fintype.card I * population d * slack (Fintype.card W) r a := by
  have hs := sum_le_sum (s := univ) fun w _ =>
    sum_le_sum (s := univ) fun i _ =>
      (H.local_law w i).power r a ha _ (rect_univ d)
  have he : ∑ z, sign z * mass u r z =
      2^r * ∑ w, ∑ i, ∑ z, sign z * u w i z ^ r := by
    have swap (w : W) : (∑ i, ∑ z, sign z * u w i z ^ r) =
        ∑ z, ∑ i, sign z * u w i z ^ r := sum_comm
    simp only [swap]
    rw [sum_comm (f := fun w z => ∑ i, sign z * u w i z ^ r)]
    simp only [mass,mul_sum]
    refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => sum_congr rfl fun i _ => ?_
    ring
  rw [he]
  refine (mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ) ≤ 2^r)).trans_eq ?_
  simp only [slack,sum_const,card_univ,nsmul_eq_mul]
  ring


end Witness

end QGCT.Catalog.Split
