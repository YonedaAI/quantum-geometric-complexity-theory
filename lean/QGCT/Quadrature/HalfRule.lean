module

public import QGCT.Quadrature.Rigidity

/-!
# Exact rule on a single half of the character group
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Quadrature

variable {J : Type*} [LinearOrder J] [Fintype J]
open Langlands.Arithmetic
variable {W : Finset J} {m c : Finset J → ℂ} {a b : J} {p : ℕ}

def halfRule (W : Finset J) (a : J) (S : Finset J) : ℂ :=
  if a ∈ S then ((2 : ℂ) ^ W.card)⁻¹ else 0

theorem half_moment (ha : a ∈ W) {A : Finset J} (hu : A ⊆ W) :
    moment W (halfRule W a) A =
      (unitMass A - if A = {a} then 1 else 0) / 2 := by
  have hp (S : Finset J) :
      halfRule W a S * parity S A =
        ((2 : ℂ) ^ W.card)⁻¹ * parity S A / 2 -
        ((2 : ℂ) ^ W.card)⁻¹ * (parity {a} S * parity A S) / 2 := by
    rw [symmetric A S]
    have eq : parity {a} S = if a ∈ S then -1 else 1 := by
      rw [parity,walsh,prod_singleton]
      simp [subsetBits,phaseSign]
    rw [eq, halfRule]
    split <;> ring
  have hs : ({a} : Finset J) ⊆ W := singleton_subset_iff.mpr ha
  have hx := constant_moment hu
  unfold moment at hx ⊢
  simp only [hp,sum_sub_distrib,← sum_div,hx]
  rw [← mul_sum,orthogonal hs hu]
  by_cases e : A = {a}
  · rw [e]; simp [unitMass]; ring
  · simp [e,Ne.symm e]

omit [Fintype J] in
theorem half_tails (ha : ∀ j ∈ W, a ≤ j)
    (hm : ∀ A ⊆ W, a ∉ A → m A = unitMass A / 2)
    (L : List J) (hl : L.Pairwise (· < ·)) (hu : L.toFinset ⊆ W) :
    tails m L = if L = [] then 0 else 1 / 2 := by
  induction L with
  | nil => simp [tails]
  | cons i L ih =>
    rw [List.toFinset_cons,insert_subset_iff] at hu
    rw [List.pairwise_cons] at hl
    have hne : a ∉ L.toFinset := fun he =>
      not_lt.mpr (ha i hu.1) (hl.1 _ (List.mem_toFinset.mp he))
    rw [tails,hm _ hu.2 hne,ih hl.2 hu.2]
    cases L <;> simp [unitMass]

theorem half_exact (hw : W.Nonempty) :
    Fixed W (1/2) (halfRule W (W.min' hw)) := by
  let i := W.min' hw
  have hi : i ∈ W := min'_mem W hw
  let x := moment W (halfRule W i)
  have hx : ∀ A ⊆ W, i ∉ A → x A = unitMass A / 2 := by
    intro A ha e
    have hn : A ≠ {i} := fun h => e (h.symm ▸ mem_singleton_self i)
    simp [x,half_moment hi ha,hn]
  intro L hl hu
  simp only [traceAt,← expression_sum]
  change 1/2 + expression W x L = _
  rw [expression,half_tails (a := i) (fun j hj => min'_le W j hj) hx L hl hu]
  by_cases e : L = []
  · subst L
    have hh (j : J) (hj : j ∈ W) :
        x {j} = (if j = i then (-1/2 : ℂ) else 0) := by
      rw [show x {j} = _ from half_moment hi (singleton_subset_iff.mpr hj)]
      by_cases he : j = i <;> simp [unitMass,he]
    simp only [List.toFinset_nil,sdiff_empty,insert_empty_eq, ↓reduceIte]
    rw [sum_congr rfl hh]
    simp [hi]; norm_num
  · have hh (j : J) (hj : j ∈ W \ L.toFinset) :
        x (insert j L.toFinset) = 0 := by
      obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
      have hn : insert j L.toFinset ≠ {i} := by
        intro he
        have hji : j = i := mem_singleton.mp (he ▸ mem_insert_self j L.toFinset)
        apply e
        rw [← List.toFinset_eq_empty_iff]
        exact eq_empty_of_forall_notMem fun z hz => hj'
          ((show z = j from (mem_singleton.mp (he ▸ mem_insert_of_mem hz)).trans hji.symm) ▸ hz)
      simp [x, half_moment hi (insert_subset hj hu),hn,unitMass]
    rw [sum_eq_zero hh]
    norm_num [e]
end QGCT.Quadrature
