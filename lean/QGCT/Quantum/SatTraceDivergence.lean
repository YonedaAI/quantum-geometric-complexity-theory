module

public import QGCT.Quantum.SatTraceSparse

/-!
# Divergence of restricted complexity on actual binary SAT tables
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatTrace

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL
open QGCT.BooleanSemantics QGCT.Quantum.Universal

open scoped Classical

variable {n k d m : ℕ} {p : Program signature n k}

variable {S T U : Block n k} {s t : Signs n k} {x y : BitString n}
    {X : Finset (BitString n)} {I : Type}

variable {N : Type} {C : NNF (Fin (width p)) N}
    {v l r : N} {z : Wire n k}

variable {q : Program signature (288*m) k}

def allowance (L : ℕ) := L / (2^49 * L.size)

lemma Good.allowance_le (hq : Good m q) (hm : 0 < m) :
    allowance (width q) ≤ m := by
  have hl := width_lower q
  have hp : 0 < (width q).size := Nat.size_pos.mpr (by omega)
  have he := hq.wires
  have hu : width q ≤ m * (2^49 * (width q).size) := by
    calc
      _ ≤ _ := width_upper q
      _ ≤ (4*(2^41*m)) * (64*(width q).size) := by
        have := Nat.size_le_size hl
        exact Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  rw [Nat.mul_comm m] at hu
  exact Nat.div_le_of_le_mul hu

lemma sq_pow (u : ℕ) (h : 4 ≤ u) : u*u ≤ 2^u := by
  induction u, h using Nat.le_induction with
  | base => decide
  | succ u hu ih =>
    rw [pow_succ]
    nlinarith

lemma power_width {u c : ℕ} (hu : 100 ≤ u) (hc : 3*c ≤ u)
    {q : Program signature (288*2^u) k} (hq : Good (2^u) q) :
    (width q)^c ≤ 2^(2^u) := by
  have hs := sq_pow u (by omega)
  have hh : width q ≤ 2^(2*u+43) := by
    have h := hq.length.2
    rw [← pow_add,Nat.size_pow] at h
    rw [show 2*u+43 = 2+(41+u)+u by omega,pow_add _ (2+_),pow_add _ 2]
    exact h.trans (Nat.mul_le_mul_left _ (by nlinarith))
  refine (Nat.pow_le_pow_left hh c).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (le_trans (by nlinarith) hs)

/-- The concrete SAT slices in the family outrun every prescribed power
scale and may be required to exceed any length threshold. -/
theorem cofinal (c t : ℕ) :
    ∃ m k, ∃ q : Program signature (288*m) k, 0 < m ∧ Good m q ∧
      t ≤ width q ∧ (width q)^c ≤ 2^m := by
  let u := 100 + 3*c + t
  have hu : 100 ≤ u := by unfold u;omega
  have hc : 3*c ≤ u := by unfold u;omega
  obtain ⟨k,q,hq⟩ := exists_good (show 0 < 2^u by positivity)
  refine ⟨_,_,q,by positivity,hq,?_,power_width hu hc hq⟩
  have hs := sq_pow u (by omega)
  have ht : t ≤ u := by unfold u;omega
  exact (show t ≤ 288*2^u by nlinarith).trans hq.length.1

/-- A polynomial upper bound fails for a canonical restricted model on
the original SAT tables. The path budget is measured in original input bits. -/
theorem sparse_divergence (c t : ℕ) :
    ∃ L ≥ t, ∀ (N : Type) [Fintype N] (D : NNF (Fin L) N),
      D.toFun = Prefix.sat.language.slice L →
      ∀ (Z : Finset (Fin L)) (a : N → ℕ), Budget D Z a →
        a D.root+Z.card ≤ allowance L → L^c < D.size := by
  obtain ⟨m,k,q,hm,hq,ht,hc⟩ := cofinal c t
  refine ⟨width q,ht,?_⟩
  intro N _ D hD Z a hb he
  exact lt_of_le_of_lt hc (lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (by omega))
    (hq.budget hm hD hb (he.trans (hq.allowance_le hm))))

theorem dnnf_divergence (c t : ℕ) :
    ∃ L ≥ t, ∀ (N : Type) [Fintype N] (D : NNF (Fin L) N),
      D.toFun = Prefix.sat.language.slice L → D.IsDecomposable → L^c < D.size := by
  obtain ⟨m,k,q,hm,hq,ht,hc⟩ := cofinal c t
  refine ⟨width q,ht,?_⟩
  intro N _ D hD he
  have hs := dnnf (p:=q) hD he hq.2 (d:=96*m) (by omega) (by omega)
  exact lt_of_le_of_lt hc (lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (by omega)) hs)

end QGCT.Quantum.SatTrace
