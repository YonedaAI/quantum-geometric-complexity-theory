module

public import QGCT.Access.Relabel
public import QGCT.BooleanSemantics.ProfileDensity

/-!
# Equal joint observations with exponentially costly instance alignment
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Access

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum

variable {m n : ℕ} {Z : Type*} [Fintype Z]

open BooleanSemantics

/-- Reveal everything except the initial selector, and the full truth
table of the oracle. The joint distribution still agrees exactly. -/
theorem joint_law {R : Type*} [AddCommMonoid R] (f : BooleanFunction m)
    (F : BitString m → (BitString m → Bool) → R) :
    ∑ x, F (Fin.tail x) (experiment f x) = ∑ x, F (Fin.tail x) (graph x) := by
  rw [← Equiv.sum_comp (perm f) (fun x => F (Fin.tail x) (graph x))]
  have h (x : BitString (m+1)) : Fin.tail (perm f x) = Fin.tail x :=
    Fin.tail_cons _ _
  exact sum_congr rfl fun x _ => by rw [h]; rfl

/-- Any one oracle procedure must serve the same family of instances. -/
theorem common (f : BooleanFunction m)
    (P : BitString m → (BitString m → Bool) → Prop) :
    (∀ x, P (Fin.tail x) (experiment f x)) ↔ ∀ x, P (Fin.tail x) (graph x) := by
  have h (x : BitString (m+1)) : Fin.tail (perm f x) = Fin.tail x :=
    Fin.tail_cons _ _
  constructor
  · intro h₀ y
    obtain ⟨x,rfl⟩ := (perm f).surjective y
    rw [h]
    exact h₀ x
  · intro h₀ x
    have hx := h₀ (perm f x)
    rw [h] at hx
    exact hx

/-- Charge the circuit making the change of labels, even if that change
is irrevocable and required to preserve only the binary answer. -/
def expensive (m s : ℕ) (f : BooleanFunction m) : Prop :=
  ∀ h : BitString (m+1) → BitString (m+1),
    (∀ x, decide (0 < Phase.born (experiment f x)) = flag (h x)) →
      s ≤ complexity interpretation h

theorem exact_cost (f : BooleanFunction m) (s : ℕ) :
    expensive m s f ↔ s ≤ complexity interpretation (single (balancedLift f)) := by
  constructor
  · intro h
    exact (h (shear f) (fun _ => rfl)).trans (upper f)
  · exact fun hs h hh => hs.trans (lower f h hh)

theorem many (hm : 8 ≤ m) :
    2^(2^m) - 2^(3*2^(m-2)) ≤ {f | expensive m (2^m / (4*m)) f}.ncard := by
  refine (hardBases_card hm).trans (Set.ncard_mono ?_)
  exact fun f hf => (exact_cost f _).mpr (hardBases_mask_lower hf 1)

theorem large :
    ∃ N, ∀ m ≥ N, ∃ f : BooleanFunction m,
      ∀ h : BitString (m+1) → BitString (m+1),
        (∀ x, decide (0 < Phase.born (experiment f x)) = flag (h x)) →
        2^m / (m:ℝ) < (complexity interpretation h : ℝ) + 1 := by
  obtain ⟨N, hN⟩ := eventually_hard_all_masks
  refine ⟨N, fun m hm => ?_⟩
  obtain ⟨f, hf⟩ := hN m hm
  refine ⟨f, fun h hh => (hf 1).trans_le (add_le_add_left ?_ 1)⟩
  exact_mod_cast lower f h hh
end QGCT.Access
