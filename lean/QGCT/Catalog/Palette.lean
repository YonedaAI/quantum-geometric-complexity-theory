module

public import QGCT.Catalog.Scale
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Counting labeled histories of shared Boolean gates

A palette has finitely many variants. In each variant it supplies an ordered
menu of distinct functions supported in one region of the Boolean cube. It
also keeps a history of the gate functions needed for that menu, one slot
per paid gate beyond a common source pool. The history determines the
variant. Any feasible catalog must accommodate all of these histories.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

/-- A family of libraries, with injective labeling by whole gate histories. -/
structure Palette (S : Pool m) (k : ℕ) where
  Label : Type
  Slot : Type
  [labels : Fintype Label]
  [slots : Fintype Slot]
  region : Set (BitString m)
  menu : Label → Fin k → BooleanFunction m
  supported : ∀ a i x, menu a i x = true → x ∈ region
  distinct : ∀ a, Function.Injective (menu a)
  history : Label → Slot → BooleanFunction m
  unique : Function.Injective history
  produce : ∀ a, Synthesis interpretation S
    (Set.range (menu a) ∪ Set.range (history a)) (Fintype.card Slot)

attribute [instance] Palette.labels Palette.slots

namespace Palette

variable {S : Pool m}

def choices (P : Palette S k) := Fintype.card P.Label

def cost (P : Palette S k) := Fintype.card P.Slot

theorem history_cost (P : Palette S k) (a : P.Label) :
    poolCost (Set.range (P.history a)) ≤ poolCost S + P.cost := by
  obtain ⟨p,hp⟩ := poolCost_spec S
  obtain ⟨_,q,hq,_,ha⟩ := P.produce a _ p hp
  exact (poolCost_le q (Set.subset_union_right.trans ha)).trans hq

theorem history_bound (P : Palette S k) (h : poolCost S + P.cost ≤ r) :
    P.choices ≤ Fintype.card (Peak m r) * (m+r) ^ P.cost := by
  choose Q hQ using fun a => (peaks_exact m r _).mp ((P.history_cost a).trans h)
  let E (a : P.Label) : Σ T : Peak m r, P.Slot → T.val :=
    ⟨Q a, fun j => ⟨P.history a j, hQ a ⟨j,rfl⟩⟩⟩
  have he : Function.Injective E := by
    intro a b hab
    exact P.unique (congrArg (fun t : Σ T : Peak m r, P.Slot → T.val =>
      fun j => (t.2 j).val) hab)
  refine (Fintype.card_le_of_injective E he).trans ?_
  rw [Fintype.card_sigma]
  refine (Finset.sum_le_sum (g := fun _ => (m+r) ^ P.cost) ?_).trans (by simp)
  intro T _
  rw [Fintype.card_fun, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Peak.card]
  exact Nat.pow_le_pow_left (min_le_left _ _) _

/-- A fixed starting menu costs nothing beyond its source. -/
def initial (f : Fin k → BooleanFunction m) (hs : ∀ i, f i ∈ S)
    (hf : Function.Injective f) : Palette S k where
  Label := Unit
  Slot := Empty
  region := {x | ∃ i, f i x = true}
  menu := fun _ => f
  supported := fun _ i _ hi => ⟨i,hi⟩
  distinct := fun _ => hf
  history := fun _ j => Empty.elim j
  unique := fun _ _ _ => Subsingleton.elim _ _
  produce := by
    intro _
    rw [Fintype.card_empty]
    apply Synthesis.of_subset
    rintro _ (⟨i,rfl⟩|⟨j,_⟩)
    · exact hs i
    exact Empty.elim j

/-- The next menu is selected from all disjunctions across the two regions. -/
def mix (P Q : Palette S k) (a : P.Label) (b : Q.Label) (ij : Fin k × Fin k) :
    BooleanFunction m := fun x => P.menu a ij.1 x || Q.menu b ij.2 x

theorem mix_injective (P Q : Palette S k) (h : Disjoint P.region Q.region)
    (a : P.Label) (b : Q.Label) : Function.Injective (P.mix Q a b) := by
  rintro ⟨i,j⟩ ⟨i',j'⟩ he
  refine Prod.ext (P.distinct a ?_) (Q.distinct b ?_)
  · funext x
    have hx := congrFun he x
    by_cases hp : x ∈ P.region
    · have hq (u) : Q.menu b u x = false :=
        Bool.eq_false_iff.mpr (fun hu => Set.disjoint_left.mp h hp (Q.supported b u x hu))
      simpa [mix,hq] using hx
    have hz (u) : P.menu a u x = false :=
      Bool.eq_false_iff.mpr (fun hu => hp (P.supported a u x hu))
    exact (hz i).trans (hz i').symm
  · funext x
    have hx := congrFun he x
    by_cases hq : x ∈ Q.region
    · have hp (u) : P.menu a u x = false :=
        Bool.eq_false_iff.mpr (fun hu => Set.disjoint_left.mp h (P.supported a u x hu) hq)
      simpa [mix,hp] using hx
    have hz (u) : Q.menu b u x = false :=
      Bool.eq_false_iff.mpr (fun hu => hq (Q.supported b u x hu))
    exact (hz j).trans (hz j').symm

end Palette

end QGCT.Catalog
