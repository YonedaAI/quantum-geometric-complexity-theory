module

public import QGCT.Catalog.Orbit
public import Mathlib.Data.Finset.Sort

/-!
# Removing repeated gate labelings using syntax alone

The retained programs are rigid under relabeling and have the least
straight-line code among programs sharing a labeled presentation.
Both tests compare finite tuples of operations and wire indices. Neither
test evaluates a gate, compares Boolean functions or queries a price.
-/

@[expose] public section

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Reduced

/-- A presentation written as fixed-width line indices. -/
def label (m k : ℕ) (u : Fin (count m k)) (π : Equiv.Perm (Fin k)) :
    Fin k → Fin (letters m k) :=
  fun i => lineCode m k (present ((programCode m k).symm u) π i)

/-- Keep rigid, least-numbered presentations. -/
def selected (m k : ℕ) : Finset (Fin (count m k)) :=
  Finset.univ.filter fun u =>
    (∀ π σ, label m k u π = label m k u σ → π = σ) ∧
    (∀ v π σ, label m k u π = label m k v σ → u ≤ v)

theorem mem_selected {u : Fin (count m k)} :
    u ∈ selected m k ↔
      (∀ π σ, label m k u π = label m k u σ → π = σ) ∧
      (∀ v π σ, label m k u π = label m k v σ → u ≤ v) := by
  rw [selected, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]

/-- Distinct retained programs and distinct relabelings give distinct words. -/
theorem label_injective (m k : ℕ) :
    Function.Injective (fun x : (selected m k) × Equiv.Perm (Fin k) => label m k x.1.val x.2) := by
  rintro ⟨u,π⟩ ⟨v,σ⟩ he
  have hu := mem_selected.mp u.property
  have hv := mem_selected.mp v.property
  have huv : u = v := Subtype.ext (le_antisymm (hu.2 _ _ _ he) (hv.2 _ _ _ he.symm))
  subst v
  exact Prod.ext rfl (hu.1 _ _ he)

theorem count_bound (m k : ℕ) :
    (selected m k).card * k.factorial ≤ letters m k ^ k := by
  simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_perm,
    Fintype.card_fin,Fintype.card_fun] using Fintype.card_le_of_injective _ (label_injective m k)

/-- Increasing enumeration of the retained program indices. -/
def representative (m k : ℕ) (i : Fin (selected m k).card) : Program signature m k :=
  (programCode m k).symm ((selected m k).orderIsoOfFin rfl i).val

theorem label_eq {u v : Fin (count m k)} {π σ : Equiv.Perm (Fin k)}
    (he : label m k u π = label m k v σ) :
    present ((programCode m k).symm u) π = present ((programCode m k).symm v) σ :=
  funext fun i => (lineCode m k).injective (congrFun he i)

end Reduced

end QGCT.Catalog
