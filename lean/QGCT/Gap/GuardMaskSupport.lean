module

public import QGCT.Gap.GuardMaskPinned

/-!
# All old inputs and all seven-bit inputs survive

The batch and price lower bounds for the masked targets
are simultaneous in the number of bits and the number
of disjoined blocks.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Guard

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {f : Wire n} {g : Wire r} {e : Vertex ⊕ Fin r ≃ Fin n}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

open QGCT.Gap.PairTests.Isolation.Promise

variable {T : Tests r} {U : Pool r} {t : Program signature n k}

namespace Scatter

open BooleanSemantics Slices
open Slices.Lift (front rear)

variable {h : Wire n} {u : Wire (n+r)} {d N : ℕ}



theorem installed_left (e : Vertex ⊕ Fin r ≃ Fin n) (x : Row) (s : BitString r)
    (i : Vertex) (b : Bool) :
    Function.update (install e x s) (e (.inl i)) b = install e (Function.update x i b) s := by
  funext j
  obtain ⟨j,rfl⟩ := e.surjective j
  cases j with
  | inl j =>
    by_cases h : j = i
    · subst j
      simp
    simp [Function.update_of_ne,h]
  | inr j => simp [Function.update_of_ne]

theorem installed_right (e : Vertex ⊕ Fin r ≃ Fin n) (x : Row) (s : BitString r)
    (i : Fin r) (b : Bool) :
    Function.update (install e x s) (e (.inr i)) b = install e x (Function.update s i b) := by
  funext j
  obtain ⟨j,rfl⟩ := e.surjective j
  cases j with
  | inl j => simp [Function.update_of_ne]
  | inr j =>
    by_cases h : j = i
    · subst j
      simp
    simp [Function.update_of_ne,h]

theorem block_support (e : Vertex ⊕ Fin r ≃ Fin n) (hg : ∃ s, g s = false) :
    7 + (Support.support g).card ≤ (Support.support (joined e g)).card := by
  have h : ((univ : Finset Vertex).disjSum (Support.support g)).image e ⊆
      Support.support (joined e g) := by
    intro j hj
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hj
    rw [Support.mem_support]
    cases j with
    | inl i =>
      obtain ⟨s,hs⟩ := hg
      obtain ⟨x,hx⟩ := Cut.seven_uses i
      refine ⟨install e x s,?_⟩
      simpa [installed_left,joined_eq,hs] using hx
    | inr i =>
      have hi : Support.Uses g i := by simpa using hj
      obtain ⟨s,hs⟩ := hi
      refine ⟨install e (ground 7) s,?_⟩
      simpa [installed_right,joined_eq,show seven (ground 7) = false from seven_zero] using hs
  simpa [card_image_of_injective _ e.injective,Vertex] using card_le_card h

theorem chain_support (hg : ∃ s, g s = false) (m : ℕ) :
    (Support.support g).card + 7*m ≤ (Support.support (chain g m)).card := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    obtain ⟨s,hs⟩ := hg
    have hz : ∃ x, chain g m x = false := ⟨_,(Xor.chain_include _ _ _).trans hs⟩
    rw [chain]
    have := block_support (next (r+7*m)) hz
    omega

theorem batch_lower (hg : ¬Static g) (m d N : ℕ) :
    batchCost {Xor.easy r m (d+1)} N + N*((Support.support g).card + 7*m) ≤
      batchCost {Xor.hard g m (d+1)} N := by
  obtain ⟨s,hs⟩ := nonstatic_values (chain_nonstatic hg m) true
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ (chain_support
    (nonstatic_values hg false) m)) _).trans (freeze_batch hs d N)

theorem price_lower (hg : ¬Static g) (m d : ℕ) :
    maximumPrice {Xor.easy r m (d+1)} + ((Support.support g).card + 7*m : ℕ) ≤
      maximumPrice {Xor.hard g m (d+1)} := by
  obtain ⟨s,hs⟩ := nonstatic_values (chain_nonstatic hg m) true
  exact (add_le_add_right (by exact_mod_cast chain_support (nonstatic_values hg false) m) _).trans
    (freeze_price hs d)

end Scatter


end QGCT.Gap.PairTests.Isolation.Guard
