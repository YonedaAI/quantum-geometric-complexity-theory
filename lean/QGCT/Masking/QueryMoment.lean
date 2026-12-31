module

public import QGCT.Masking.QueryParity
public import QGCT.Masking.LayerOdd

/-!
# An exact converse to the coherent query expansion

The secret translation is chosen uniformly once and shared by all
queries. Equality of every t-query acceptance probability is equivalent
to equality of every translated moment through order 2t. One workspace
bit and one final rank-one projection suffice to test all these moments.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum

namespace Coherent

variable {n d t : ℕ} {f g : BooleanFunction n}

def response (f : BooleanFunction n) (x : Option (BitString n)) :=
  sign (x.isSome && f (x.getD (origin n)))

theorem cover (hd : d ≤ t+t) (xs : Fin d → BitString n) :
    ∃ y : Fin (t+t) → Option (BitString n), ∀ f,
      ∏ i, response f (y i) = ∏ i, sign (f (xs i)) := by
  suffices ∀ m : ℕ, d ≤ m → ∃ y : Fin m → Option (BitString n), ∀ f,
      ∏ i, response f (y i) = ∏ i, sign (f (xs i)) from this _ hd
  intro m hm
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le hm
  refine ⟨Fin.append (fun i => some (xs i)) (fun _ => none),fun f => ?_⟩
  rw [Fin.prod_univ_add]
  simp [Fin.append_left,Fin.append_right,response,sign]

theorem plan (hd : d ≤ 2*t) (xs : Fin d → BitString n) :
    ∃ s : Plan n, ∀ f, ∏ j ∈ range t, phase (s j) f = ∏ i, sign (f (xs i)) := by
  obtain ⟨y,hy⟩ := cover (t := t) (by omega : d ≤ t+t) xs
  let s (j : ℕ) (b : Bool) : Option (BitString n) :=
    if h : j < t then
      if b then y (Fin.natAdd t ⟨j,h⟩) else y (Fin.castAdd t ⟨j,h⟩)
    else none
  refine ⟨s,fun f => ?_⟩
  rw [← hy,Fin.prod_univ_add,← prod_mul_distrib]
  rw [← Fin.prod_univ_eq_prod_range (fun j => phase (s j) f)]
  apply prod_congr rfl
  intro i _
  simp [phase,s,value,addr,response,i.isLt]
  rfl

theorem readout (hd : d ≤ 2*t) (xs : Fin d → BitString n) :
    ∃ s : Plan n, ∀ f, 2 * total f (initial s) (gates s) (project (s t)) t =
      2^n + moment f xs := by
  obtain ⟨s,hs⟩ := plan hd xs
  refine ⟨s,fun f => ?_⟩
  simp only [total,mul_sum,run_prob,hs,sum_add_distrib,moment,translates]
  simp [BitString]

theorem agreement_of_same (h : Same f g t) : Agreement f g (2*t) := by
  intro d hd xs
  obtain ⟨s,hs⟩ := readout hd xs
  apply add_left_cancel (a := (2:ℝ)^n)
  rw [← hs,← hs,h Bool (initial s) (packet_unit _ _) _ _ (project_symm _) (project_bound _)]

theorem same_iff (f g : BooleanFunction n) (t : ℕ) :
    Same f g t ↔ Agreement f g (2*t) := ⟨agreement_of_same,same_of_agreement⟩

theorem degree_iff (n t r : ℕ) :
    Layers.Determines (n := n) r (fun f g => Same f g t) ↔ Layers.Cutoff n (2*t) r :=
  Layers.sharp (fun _ _ _ _ h => same_of_agreement h.agreement) (fun _ _ _ => agreement_of_same)

end Coherent

end QGCT.Masking
