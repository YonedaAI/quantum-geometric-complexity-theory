module

public import QGCT.Masking.QuerySupport

/-!
# Query lower bounds from the edge boundary of a Boolean class

One isolated member supplies a family of outside neighbors with
address incidence one. Each experiment has limited aggregate bias
on that family. A test panel may use either sign on each neighbor.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Coherent

variable {n t k : ℕ} {C : Finset (BooleanFunction n)}
   {S : Finset (BitString n)} {g : BooleanFunction n}

def neighbors (g : BooleanFunction n) (S : Finset (BitString n)) :=
  Sᶜ.image (fun x => toggle x g)

theorem toggle_diff (x a : BitString n) (g : BooleanFunction n) :
    toggle x g a ≠ g a ↔ a = x := by
  by_cases h : a = x <;> simp [toggle,flipSet,h]

theorem neighbors_card (g : BooleanFunction n) (S : Finset (BitString n)) :
    #(neighbors g S) + #S = 2^n := by
  have hi : Function.Injective (fun x => toggle x g) := by
    intro a x he
    apply (toggle_diff x a g).mp
    change toggle a g = toggle x g at he
    rw [← he]
    exact (toggle_diff a a g).mpr rfl
  rw [neighbors,card_image_of_injective _ hi,free_count]

theorem neighbors_incidence (a : BitString n) :
    #{f ∈ neighbors g S | f a ≠ g a} ≤ 1 := by
  apply card_le_one.mpr
  intro f hf h hh
  have he {u} (hu : u ∈ (neighbors g S).filter fun u => u a ≠ g a) : u = toggle a g := by
    obtain ⟨hx,hd⟩ := mem_filter.mp hu
    obtain ⟨x,_,rfl⟩ := mem_image.mp hx
    rw [(toggle_diff x a g).mp hd]
  exact (he hf).trans (he hh).symm

theorem Pinned.neighbors (hp : Pinned C g S) {f} (hf : f ∈ Coherent.neighbors g S) :
    f ∉ C := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hf
  exact hp.outside (singleton_subset_iff.mpr hx) (by simp)

theorem Experiment.boundary (E : Experiment n t) (hc : #C ≤ 2^k) (h₀ : C.Nonempty)
    {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ g ∈ C, ∀ f ∉ C, δ ≤ E.accept g - E.accept f) :
    ((2:ℝ)^n-k)*δ ≤ 4*(t:ℝ)^2 := by
  obtain ⟨g,S,hp,hk⟩ := isolate h₀ hc
  have hs : (2:ℝ)^n - k ≤ #(neighbors g S) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (neighbors_card g S).symm.le.trans (Nat.add_le_add_left hk _)
  apply (mul_le_mul_of_nonneg_right hs hδ).trans
  rw [← nsmul_eq_mul,← sum_const]
  have he := E.signed (g := g) (F := neighbors g S) neighbors_incidence
  rw [Nat.cast_one,mul_one] at he
  exact (sum_le_sum fun _ hf => h _ hp.1 _ (hp.neighbors hf)).trans (le_abs_self _ |>.trans he)

namespace Panel

variable {I : Type*} [Fintype I] (P : Panel n I)

/-- Every cross-class pair is separated by at least one of the tests
at its individual required gap. -/
def separates (C : Finset (BooleanFunction n)) : Prop :=
  ∀ g ∈ C, ∀ f ∉ C, P.detects g f

theorem boundary (hc : #C ≤ 2^k) (h₀ : C.Nonempty) (h : P.separates C) :
    (2:ℝ)^n ≤ k + 8*P.budget := by
  obtain ⟨g,S,hp,hk⟩ := isolate h₀ hc
  have hs : (2:ℝ)^n ≤ k + #(neighbors g S) := by
    rw [add_comm]
    exact_mod_cast (neighbors_card g S).symm.le.trans (Nat.add_le_add_left hk _)
  apply hs.trans
  apply add_le_add_right
  rw [show (#(neighbors g S):ℝ) = ∑ _ ∈ neighbors g S, (1:ℝ) by simp]
  apply (sum_le_sum fun _ hf => P.detects_score (h _ hp.1 _ (hp.neighbors hf))).trans
  unfold score budget
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro i _
  rw [← sum_div,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (P.positive i).le
  simpa using (P.test i).absolute (g := g) (F := neighbors g S) neighbors_incidence

end Panel
end Coherent

end QGCT.Masking
