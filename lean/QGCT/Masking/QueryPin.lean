module

public import QGCT.Masking.QueryFamily
public import QGCT.Masking.QueryExpansion
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# A Boolean subcube meeting a small comparison class once

Repeated restriction to a minority color at a disputed address
isolates one member using at most the logarithm of the class size.
Its remaining free addresses support both sensitivity and degree bounds.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Coherent

variable {n k : ℕ} {C : Finset (BooleanFunction n)} {g : BooleanFunction n}
  {S : Finset (BitString n)}

def Pinned (C : Finset (BooleanFunction n)) (g : BooleanFunction n)
    (S : Finset (BitString n)) : Prop :=
  g ∈ C ∧ ∀ f ∈ C, (∀ x ∈ S, f x = g x) → f = g

theorem isolate_lt (h₀ : C.Nonempty) (h : #C < 2^(k+1)) :
    ∃ g S, Pinned C g S ∧ #S ≤ k := by
  classical
  obtain ⟨g,hg⟩ := h₀
  induction k generalizing C g with
  | zero =>
    have hl : #C ≤ 1 := by norm_num at h; omega
    exact ⟨g,∅,⟨hg,fun f hf _ => card_le_one.mp hl f hf g hg⟩,by simp⟩
  | succ k ih =>
    by_cases ha : ∀ f ∈ C, f = g
    · exact ⟨g,∅,⟨hg,fun f hf _ => ha f hf⟩,by simp⟩
    push Not at ha
    obtain ⟨f,hf,hd⟩ := ha
    obtain ⟨x,hx⟩ : ∃ x, f x ≠ g x := not_forall.mp (mt funext hd)
    let p (u : BooleanFunction n) := u x = g x
    have hs : ∃ q : Bool → Prop, ∃ D : Finset (BooleanFunction n),
        (∀ u, u ∈ D ↔ u ∈ C ∧ q (u x)) ∧ D.Nonempty ∧ #D < 2^(k+1) := by
      by_cases hl : #(C.filter p) < 2^(k+1)
      · exact ⟨(· = g x),C.filter p, fun _ => mem_filter,
          ⟨g,mem_filter.mpr ⟨hg,rfl⟩⟩,hl⟩
      refine ⟨(· ≠ g x),C.filter (fun u => ¬p u), fun _ => mem_filter,
        ⟨f,mem_filter.mpr ⟨hf,hx⟩⟩,?_⟩
      have he := card_filter_add_card_filter_not (s := C) p
      rw [pow_succ] at h
      omega
    obtain ⟨q,D,hD,⟨u,hu⟩,hk⟩ := hs
    obtain ⟨v,S,⟨hv,hv'⟩,hle⟩ := ih hk u hu
    have he := (hD v).mp hv
    refine ⟨v,insert x S,⟨he.1,?_⟩,(card_insert_le ..).trans (Nat.succ_le_succ hle)⟩
    intro w hw hw'
    refine hv' w ((hD w).mpr ⟨hw,?_⟩) (fun i hi => hw' i (mem_insert_of_mem hi))
    rw [hw' x (mem_insert_self ..)]
    exact he.2

theorem isolate (h₀ : C.Nonempty) (h : #C ≤ 2^k) :
    ∃ g S, Pinned C g S ∧ #S ≤ k := by
  exact isolate_lt h₀ (h.trans_lt (pow_lt_pow_right₀ (by decide) (Nat.lt_succ_self _)))

def flipSet (g : BooleanFunction n) (T : Finset (BitString n)) : BooleanFunction n :=
  fun x => if x ∈ T then !(g x) else g x

@[simp] theorem flipSet_empty (g : BooleanFunction n) : flipSet g ∅ = g := by
  funext x
  simp [flipSet]

theorem Pinned.outside (hp : Pinned C g S) {T : Finset (BitString n)}
    (ht : T ⊆ Sᶜ) (hne : T ≠ ∅) : flipSet g T ∉ C := by
  intro hf
  have he := hp.2 _ hf (fun x hx => by
    have hn : x ∉ T := fun h => mem_compl.mp (ht h) hx
    simp [flipSet,hn])
  obtain ⟨x,hx⟩ := ne_empty_iff_nonempty.mp hne
  have hz := congrFun he x
  simp [flipSet,hx] at hz

theorem free_count (S : Finset (BitString n)) : #Sᶜ + #S = 2^n := by
  simp [BitString]

end Coherent

end QGCT.Masking
