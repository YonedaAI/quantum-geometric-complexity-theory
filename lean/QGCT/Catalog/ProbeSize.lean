module

public import QGCT.Catalog.Probe

/-!
# A sharp leading term for the number of exact cost queries

Any fixed collection of requests forcing positive prices on all
functions of cost above four has to meet almost one face per pair of
complements. One representative singleton per complementary pair
actually recovers every singleton price to within two gates.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Unary

open Sparse

variable {f g : BooleanFunction m} {S : Pool m}

theorem face_contains (hs : S ∈ face f) (hu : S ⊆ cone g) : f ∈ cone g := by
  rcases ((face_iff _ _).mp hs).2 with h|h
  · exact hu h
  exact cone_trans (show f ∈ cone (neg f) from ⟨Bool.not,neg_neg _⟩) (hu h)

theorem face_unique (u v : Large m) (hu : S ∈ face u.val.val) (hv : S ∈ face v.val.val) :
    u = v := by
  have hx := face_contains hu ((face_iff _ _).mp hv).1
  rcases cone_cases hx with he|he|hc
  · exact Subtype.ext (Subtype.ext he)
  · have := congrFun he (fun _ => false)
    simp [neg,u.val.property,v.val.property] at this
  exact (sign_variable u false hc).elim

def Positive (D : Set (Pool m)) := ∀ f : BooleanFunction m,
    4 < complexity interpretation (single f) → ∀ p : Price m, Observed D p → 0 < p.value {f}

theorem positive_lower {D : Set (Pool m)} (hd : Positive D) :
    Fintype.card (Large m) ≤ Fintype.card D := by
  have h (u : Large m) : ∃ S : D, S.val ∈ face u.val.val := by
    have hu := not_le.mp u.property
    obtain ⟨S,hS,hf⟩ := (test_iff D hu).mp (hd _ hu)
    exact ⟨⟨S,hS⟩,hf⟩
  choose E hE using h
  exact Fintype.card_le_of_injective E (fun u v he =>
    face_unique u v (hE u) (by rw [he]; exact hE v))

theorem half_lower {D : Set (Pool m)} (hd : Positive D) :
    2^(2^m) ≤ 2 * Fintype.card D + 2 * ((4 * letters m 4)^4 * (m+4)) := by
  have := positive_lower hd
  have := missing m
  have := ground_card m
  omega

def representatives (m : ℕ) : Set (Pool m) :=
  Set.range (fun g : Ground m => ({g.val} : Pool m))

theorem half_exact (m : ℕ) : Fintype.card (representatives m) * 2 = 2^(2^m) := by
  have hi : Function.Injective (fun g : Ground m => ({g.val} : Pool m)) :=
    fun _ _ h => Subtype.ext (Set.singleton_injective h)
  rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,representatives,
    Set.ncard_range_of_injective hi,Nat.card_eq_fintype_card,ground_card]

theorem representatives_recover {p : Price m} (hp : Observed (representatives m) p)
    (f : BooleanFunction m) :
    complexity interpretation (single f) ≤ p.value {f} + 2 := by
  let g := normalize f
  have hh : g.val ∈ cone f := by
    change (if f (fun _ => false) then neg f else f) ∈ cone f
    split
    · exact cone_neg _
    exact cone_self _
  have ht : f ∈ cone g.val := by
    have he := sign_cone g (f (fun _ => false))
    rwa [show sign g (f (fun _ => false)) = f from sign_normalize _] at he
  have hv : p.value {g.val} ≤ p.value {f} + 1 :=
    (p.mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))).trans
      (one_step p (Set.mem_singleton f) hh)
  have he := (hp {g.val} ⟨g,rfl⟩).trans (optimalPrice_singleton g.val)
  have := one_member ht
  omega

theorem representatives_positive (m : ℕ) : Positive (representatives m) := by
  intro f hf p hp
  have := representatives_recover hp f
  omega

end Unary

end QGCT.Catalog
