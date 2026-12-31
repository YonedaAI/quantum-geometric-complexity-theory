module

public import QGCT.Cycles.SatCloudBranch

/-!
# Unrestricted labels of reduced degree with small clouds

The sum of all interpolated point indicators agrees with SAT on
negatives and on positives with few witnesses. No complexity bound
is assumed or asserted for this unrestricted label.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace CloudGeometry

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity

variable {n d p q k r : ℕ} {f : Word → Bool}


namespace Suffix
open QGCT.Deletion (formula parse clause lit semantics)
variable {I : Type} {b m t : ℕ}

namespace Census

namespace Interpolate
variable {x y u v : Word} {a s j : ℕ} {g h : Word → Bool}

variable {M : ℕ}

def safe (a d n : ℕ) (x : Word) := x ∈ sat.language ∧
  2^n ≤ Fintype.card (Accepted x n) * 2^(2^a+d)

def selected (x y : Word) := if x = y then decide (x ∈ sat.language) else 0

theorem indicator (a d : ℕ) (hx : x.length = n) :
    ∃ g, Save n (a*d) g ∧ ∀ y : Word, y.length = n → g y ≠ selected x y → safe a d n y := by
  by_cases hh : x ∈ sat.language
  · obtain ⟨τ,hτ⟩ := (semantics _).mp hh
    obtain ⟨g,hg⟩ := interpolate a d x hτ
    refine ⟨g,by rw [← hx];exact hg.1,fun y hy hne => ?_⟩
    have he : selected x y = point x y := by
      by_cases he : x = y
      · rw [selected,ite_eq_left he,point,decide_eq_true he.symm,decide_eq_true hh]
      rw [selected,ite_eq_right he,point,decide_eq_false (Ne.symm he)]
      rfl
    have hp := hg.2 y (hy.trans hx.symm) (by rwa [← he])
    exact ⟨hp.positive,hp.density hy⟩
  refine ⟨_,save_zero ..,fun y _ hne => (hne ?_).elim⟩
  rw [selected,decide_eq_false hh]
  split <;> rfl

theorem selected_sum (hy : y.length = n) :
    (∑ u : BitString n, selected (List.ofFn u) y) = decide (y ∈ sat.language) := by
  refine Eq.trans ?_ (total_point hy (decide (y ∈ sat.language)))
  refine sum_congr rfl (fun u _ => ?_)
  by_cases he : List.ofFn u = y
  · rw [selected,he]
  simp only [selected,ite_eq_right he]

theorem sum_save {F : I → Word → Bool} (hF : ∀ i, Save n d (F i)) (S : Finset I) :
    Save n d (fun y => ∑ i ∈ S, F i y) := by
  induction S using Finset.induction_on with
  | empty => simpa using save_zero n d
  | @insert i S hi ih => simpa only [sum_insert hi] using (hF i).add ih

theorem approximation (a d n : ℕ) :
    ∃ g : Word → Bool, Save n (a*d) g ∧
      ∀ y : Word, y.length = n → g y ≠ decide (y ∈ sat.language) → safe a d n y := by
  choose G hg he using (fun u : BitString n => indicator a d (List.length_ofFn (f := u)))
  refine ⟨_,sum_save hg univ,fun y hy hne => ?_⟩
  by_contra h
  exact hne ((sum_congr rfl (fun u _ => by_contra (fun hn => h (he u y hy hn)))).trans
    (selected_sum hy))

theorem reduced_degree (a d n : ℕ) (hm : 2^(2^a+d) ≤ M) :
    ∃ g : Word → Bool, Low n (n-a*d) g ∧ Cap g n M := by
  obtain ⟨g,hg,he⟩ := approximation a d n
  refine ⟨g,hg.1,cap_of_density (fun y hy hno => ?_) (fun y hy hh hf => ?_)⟩
  · by_contra hn
    exact hno (he y hy (by rwa [decide_eq_false hno])).1
  exact (he y hy (by rw [hf,decide_eq_true hh];decide)).2.trans (Nat.mul_le_mul_left _ hm)


end Interpolate

end Census

end Suffix

end CloudGeometry

end QGCT.Cycles
