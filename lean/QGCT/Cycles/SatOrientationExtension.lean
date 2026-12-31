module

public import QGCT.Cycles.SatOrientationShift

/-!
# A fixed polynomial comparison preserving the entire geometric package

Only the existence of a polynomial extension on the prescribed promise
is needed. Every supplement below can hold at all lengths at once.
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

namespace Orientation

open Cslib.Logic.PL
variable {A B D : Description} {R : List Bool → Bool}

open Anchor (incidence)
open QGCT.Catalog.Split (Singletons)

structure Keeps (R : List Bool → Bool) (b : ℕ) (D : Description) : Prop where
  length : D.length = Polynomial.X
  promise : Fixed sat D R
  single : SingletonRows D
  first : ∀ x : List Bool, x.length ≤ b → ∀ w, D.check (x,w) = sat.check (x,w)
  pairs : PairData sat D
  orbit : ∀ (K : Type) [Field K] (n : ℕ), Orbit (incidence K sat n) (incidence K D n)

theorem preserved (hR : Legal R) (b : ℕ) :
    Keeps R b (preserve hR (max 100 b)) where
  length := rfl
  promise := preserve_promise _ _
  single := unit_rows _ _
  first _ hx := preserve_short _ _ (hx.trans (le_max_right ..))
  pairs := preserve_pair _ _
  orbit K _ n := incidence_orbit K hR (le_max_left ..) n

theorem keeps_iff (hR : Legal R) (b : ℕ) :
    (∃ L ∈ P encBits, Extends sat R L) ↔ ∃ D : Description,
      D.language ∈ P encBits ∧ Keeps R b D := by
  constructor
  · exact fun h => ⟨_,(preserve_poly hR _).mpr h,preserved hR b⟩
  rintro ⟨D,hd,h⟩
  exact ⟨_,hd,fixed_extends sat_length h.length h.promise⟩

def Bounded (D : Description) := ∃ b, ∀ (K : Type) [Field K] (c m : ℕ), (grid D c m K).rank ≤ b

theorem bounded_iff (D : Description) : Bounded D ↔ D.language ∈ P encBits := by
  constructor
  · rintro ⟨b,h⟩
    by_contra hn
    obtain ⟨i,hi⟩ := (((Filter.tendsto_atTop.mp
      ((rank_limit D ℚ).mpr hn)) (b+1))).exists
    exact (h ℚ i i).not_gt hi
  intro hp
  obtain ⟨b,hb⟩ := (cutoff_bounded _).mpr hp
  refine ⟨b+1,fun K _ c m => ?_⟩
  rw [grid_rank,← Finset.card_range (b+1)]
  apply card_le_card
  intro a ha
  obtain ⟨j,_,rfl⟩ := ((mem_seen _ _ _).mp ha).1
  exact mem_range.mpr (Nat.lt_succ_of_le (hb (Set.mem_range_self j)))

theorem extension_barrier (hR : Legal R) (b : ℕ) :
    (∃ L ∈ P encBits, Extends sat R L) ↔
      ∃ D : Description, Bounded D ∧ Keeps R b D := by
  simp only [bounded_iff,keeps_iff hR b]

theorem Keeps.prefix (g : Keeps R n D) (c : ℕ) (K : Type*) [Field K] :
    grid D c n K = grid sat c n K := by
  ext i j
  rw [QGCT.Prefix.entry,QGCT.Prefix.entry,same_prefix_cutoff g.length sat_length
    (m := j.val) (fun x w hx _ => g.first x (hx.trans (Nat.le_of_lt_succ j.isLt)) w)]

def outside (b : ℕ) := preserve (R := fun _ => false) (.const false) (max 100 b)

theorem example_fixed (b : ℕ) :
    Bounded (outside b) ∧ Keeps (fun _ => false) b (outside b) := by
  refine ⟨(bounded_iff _).mpr ((preserve_poly ..).mpr ?_),preserved _ _⟩
  exact ⟨∅,empty_mem_P,fun _ hx => Bool.false_ne_true hx |>.elim⟩

open FiniteField PowerSeries QGCT.Langlands QGCT.Langlands.Arithmetic

variable {k : Type*} [Field k] [Fintype k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {a : ℕ} [NeZero a] {H : Subgroup (Gal(Extension k p a / k))}
    [Fintype (Gal(Extension k p a / k) ⧸ H)] [DecidableEq (Gal(Extension k p a / k) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s t : CosetSection H)


theorem Keeps.arithmetic {b : ℕ} (g : Keeps R b D) (n : ℕ) :
    Orbit (coefficients h s sat n) (coefficients h t D n) ∧
      (∀ J T U : Finset (Fin n), correlation h s sat J T U = correlation h t D J T U) ∧
      Orbit (Anchor.gaps h s t sat n) (Anchor.gaps h s t D n) := by
  refine ⟨(g.pairs.relates n).coeff_orbit h s t,g.pairs.correlation_eq h s t,?_⟩
  rw [Anchor.matrix_forward,Anchor.matrix_forward]
  exact (((g.orbit ℂ n).change_basis (right_inverse n)
    (left_inverse n)).post (Anchor.characters n)).scale _

end Orientation

end PrefixGeometry

end QGCT.Cycles
