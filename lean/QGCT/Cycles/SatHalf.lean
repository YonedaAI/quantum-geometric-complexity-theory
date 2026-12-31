module

public import QGCT.Cycles.SatDimension

/-!
# At most half the input bits, rounded up, recover all SAT witness multiplicities

Use arbitrary masks of bounded size. A separate bijection between rows is
allowed for every mask. Its witness component is unconstrained.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace PrefixGeometry
open Cslib Cslib.Encoding Cslib.Complexity Cslib.Circuits.Boolean
open Turing.MultiTapeTM QGCT.Prefix

open Switching Switching.Profiles

variable {n r : ℕ}

namespace Frame

def mass (f : Predicate n r) (x : BitString n) : ℤ :=
  ∑ w, if f x w then (1:ℤ) else 0

theorem marginal_mass (f : Predicate n r) (S : Finset (Fin n)) (x : BitString n) :
    marginal (mass f) S x =
      ∑ u : Pair n r, if fixes S x u.1 ∧ f u.1 u.2 = true then (1:ℤ) else 0 := by
  rw [marginal,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro y _
  by_cases h : fixes S x y <;> simp [h,mass]

theorem hits_mass (f : Predicate n r) (S : Finset (Fin n)) :
    (hits f S : ℤ) = marginal (mass f) S (fun _ => false) := by
  rw [marginal_mass,hits,jointCount,card_filter,Nat.cast_sum]
  apply sum_congr rfl
  intro u _
  have he : fixes S (fun _ => false) u.1 ↔ (∀ i ∈ S, u.1 i = false) :=
    forall_congr' fun i => forall_congr' fun _ => eq_comm
  simp only [forall_mem_insertNone, readout, Bool.not_eq_true', he]
  simp [and_comm]

theorem equal_marginals {f g : Predicate n r} {S : Finset (Fin n)} (h : matching f g S)
    (x : BitString n) : marginal (mass f) S x = marginal (mass g) S x := by
  rw [marginal_mass,marginal_mass]
  obtain ⟨π,hπ⟩ := (matching_iff ..).mp h
  apply Fintype.sum_equiv π
  intro u
  have he : fixes S x u.1 ↔ fixes S x (π u).1 := by
    unfold fixes
    exact forall_congr' fun j => forall_congr' fun hj => by rw [(hπ u).2 j hj]
  simp only [he,(hπ u).1]

theorem marginal_sub (a b : BitString n → ℤ) (S : Finset (Fin n)) (x : BitString n) :
    marginal (a-b) S x = marginal a S x - marginal b S x := by
  simp only [marginal,Pi.sub_apply,← sum_sub_distrib]
  apply sum_congr rfl
  intro y _
  by_cases h : fixes S x y <;> simp [h]

theorem vanish_mass {f g : Predicate n r} {d : ℕ} (h : compares f g d) :
    vanishes (mass f - mass g) d := by
  intro S hs x
  rw [marginal_sub,equal_marginals (h S hs),sub_self]

theorem mass_nonzero {f : Predicate n r} {x : BitString n} (h : mass f x ≠ 0) :
    ∃ w, f x w = true := by
  by_contra! hn
  exact h (by simp [mass,hn])

theorem half_mass {g : Predicate n n} (h : compares (rows sat n) g ((n+1)/2)) :
    mass (rows sat n) = mass g := by
  apply sub_eq_zero.mp
  have hs : supports Condition.initial (mass (rows sat n) - mass g) := by
    intro x hx
    by_cases hm : mass (rows sat n) x = 0
    · have hg : mass g x ≠ 0 := fun he => hx (by simp [hm,he])
      obtain ⟨w,hw⟩ := mass_nonzero hg
      exact competitor h x w hw
    obtain ⟨w,hw⟩ := mass_nonzero hm
    exact supports_sat x w hw
  exact funext (interpolate _ hs (vanish_mass h))

theorem full_of_mass {f g : Predicate n r} (h : mass f = mass g) : matching f g univ := by
  apply matching_of_hits
  intro S
  apply Int.ofNat_inj.mp
  rw [hits_mass,hits_mass,h]

theorem half (g : Predicate n n) :
    compares (rows sat n) g ((n+1)/2) ↔ matching (rows sat n) g univ :=
  ⟨fun h => full_of_mass (half_mass h), fun h S _ => matching_mono h (subset_univ S)⟩

theorem half_grid {D : Description} {m : ℕ} (hd : D.length = Polynomial.X)
    (h : ∀ n ≤ m, compares (rows sat n) (rows D n) ((n+1)/2)) (K : Type*) [Field K] (c : ℕ) :
    grid sat c m K = grid D c m K :=
  prefix_grid hd (fun _ hn => (glue_masks _).mpr ((half _).mp (h _ hn))) K c

end Frame

end PrefixGeometry

end QGCT.Cycles
