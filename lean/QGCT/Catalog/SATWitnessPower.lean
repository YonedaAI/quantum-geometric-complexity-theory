module

public import QGCT.Catalog.SATWitnessBias

/-!
# Power discrepancy for mixtures of bounded rectangle partitions

The accepting set of each fixed seed splits into at most 2^j
rectangles. Intersecting with one more such partition multiplies
the number of terms by at most 2^j. Induction avoids constructing
a machine with additional tapes for the repetitions.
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

def Partitioned (j : ℕ) (A : Finset (Point d)) : Prop :=
  ∃ (β : Type) (f : Point d → β), (A.image f).card ≤ 2^j ∧
    ∀ x ∈ A, ∀ y ∈ A, f x = f y → (x.1,y.2) ∈ A ∧ f (x.1,y.2) = f x

def hit (A : Finset (Point d)) (z : Point d) : ℝ := if z ∈ A then 1 else 0

def Mixture (j : ℕ) (u : Point d → ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (A : I → Finset (Point d)),
    (∀ i, Partitioned j (A i)) ∧ ∀ z, ∑ i, hit (A i) z = Fintype.card I * u z

variable {A B : Finset (Point d)} {u : Point d → ℝ}

theorem Partitioned.restrict (H : Partitioned j B) (hA : Rect A) {f : Point d → ℝ}
    (h : ∀ R : Finset (Point d), Rect R → (∑ z ∈ R, f z) ≤ population d / 2^(a+j)) :
    ∑ z ∈ A, hit B z * f z ≤ population d / 2^a := by
  obtain ⟨β,g,hg,hm⟩ := H
  let F := B.image g
  let S := A.filter (fun z => z ∈ B)
  have hF : ∀ z ∈ S, g z ∈ F := fun _ hz => mem_image_of_mem _ (mem_filter.mp hz).2
  have hr (i : β) : Rect (S.filter fun z => g z = i) := by
    intro x hx y hy
    obtain ⟨hx,h₁⟩ := mem_filter.mp hx
    obtain ⟨hy,h₂⟩ := mem_filter.mp hy
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    obtain ⟨hu,he⟩ := hm x hx' y hy' (h₁.trans h₂.symm)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hA x hx y hy,hu⟩,he.trans h₁⟩
  have he : ∑ z ∈ A, hit B z*f z = ∑ z ∈ S, f z := by
    simp [S,sum_filter,hit,ite_mul]
  rw [he,← sum_fiberwise_of_maps_to hF f]
  refine (sum_le_sum (fun i _ => h _ (hr i))).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hn := population_pos d
  have hu : (F.card : ℝ) ≤ 2^j := by exact_mod_cast hg
  refine (mul_le_mul_of_nonneg_right hu (by positivity)).trans_eq ?_
  rw [pow_add]
  field_simp

theorem Mixture.power (H : Mixture j u) (r a : ℕ) (ha : 2*(a+j*r) ≤ d)
    (A : Finset (Point d)) (hA : Rect A) :
    (∑ z ∈ A, sign z * u z ^ r) ≤ population d / 2^a := by
  induction r generalizing a A with
  | zero =>
    simp only [pow_zero,mul_one]
    exact (le_abs_self _).trans (base hA (by simpa using ha))
  | succ r ih =>
    obtain ⟨I,hI,hi,B,hB,he⟩ := H
    have hstep (i : I) := (hB i).restrict (a := a) hA
      (f := fun z => sign z * u z ^ r)
      (fun R hR => ih (a+j) (by rw [Nat.mul_succ] at ha; omega) R hR)
    have hu := sum_le_sum (s := univ) fun i _ => hstep i
    rw [sum_const,card_univ,nsmul_eq_mul,sum_comm] at hu
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card I by positivity)
    refine le_trans (le_of_eq ?_) hu
    rw [mul_sum]
    refine sum_congr rfl (fun z _ => ?_)
    rw [← sum_mul,he,pow_succ]
    ring


end Witness

end QGCT.Catalog.Split
