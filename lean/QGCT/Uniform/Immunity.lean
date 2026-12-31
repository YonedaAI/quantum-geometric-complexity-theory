module

public import QGCT.Uniform.Spread

/-!
# No infinite EXP subset of the support

The moved words cannot be singled out even on an infinite sparse
sequence of lengths. Any two disjoint predicates in EXP that
correctly label some moved and some fixed words can jointly say
something on only a bounded number of words at any length.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Complexity Cslib.Encoding Filter
open Turing Turing.MultiTapeTM Cslib.Complexity.Ladner Cslib.Complexity.RecursiveCore
open scoped Classical

namespace QGCT.Uniform.Level

namespace Detector

variable (U : Detector) {B : Set Word}

theorem same_first :
    ∀ᶠ n in atTop, firstBit (U.pair (n,false)) = firstBit (U.pair (n,true)) := by
  filter_upwards [U.quiet _ first_poly] with n hn
  change firstBit (U.pair (n,false)) = true ↔ firstBit (U.pair (n,true)) = true at hn
  exact Bool.eq_iff_iff.mpr hn

theorem fixed_opposite {n : ℕ} (hn : firstBit (U.pair (n,false)) = firstBit (U.pair (n,true)))
    {x : Word} (hx : x.length = n+1) (hb : firstBit (U.pair (n,false)) ≠ firstBit x) :
    swap U.pair x = x := by
  apply swap_fixed
  rintro ⟨⟨m,b⟩,rfl⟩
  rw [U.preserves] at hx
  obtain rfl := Nat.succ.inj hx
  cases b
  · exact hb rfl
  exact hb hn

theorem immune (hb : B ∈ EXP encBits) (hm : ∀ x ∈ B, swap U.pair x ≠ x) : B.Finite := by
  by_contra hi
  obtain ⟨n,⟨x,hx,hl,hd⟩,hn⟩ := ((U.hit (opposite_exp hb) (opposite_large hi)).and_eventually
    U.same_first).exists
  exact hm x hx (U.fixed_opposite hn (hl.trans (U.preserves n false)) (of_decide_eq_true hd))

theorem stationary (hb : B ∈ EXP encBits) (hm : ∀ x ∈ B, swap U.pair x = x) :
    Covered B :=
  (U.capacity hb).mp (Eventually.of_forall hm)

theorem partial_decision {F M : Set Word} (hf : F ∈ EXP encBits) (hm : M ∈ EXP encBits)
    (hfixed : ∀ x ∈ F, swap U.pair x = x) (hmove : ∀ x ∈ M, swap U.pair x ≠ x) :
    M.Finite ∧ Covered (F ∪ M) := by
  have hfin := U.immune hm hmove
  refine ⟨hfin,(U.capacity (by
    rw [← compl_compl (F ∪ M),Set.compl_union]
    exact compl_mem_EXP (exp_inter (compl_mem_EXP hf) (compl_mem_EXP hm)))).mp ?_⟩
  filter_upwards [hfin.compl_mem_cofinite] with x hx
  exact fun h => hfixed x (h.resolve_right hx)

theorem avoids (hc : Covered B) :
    ∀ᶠ n in atTop, ∀ b : Bool, U.pair (n,b) ∉ B := by
  have h (b : Bool) := (port_infinity U.pair b).eventually (hc.fixed U.preserves)
  filter_upwards [h false,h true] with n h₁ h₂
  intro b
  have hh : U.pair (n,b) ∈ B → swap U.pair (U.pair (n,b)) = U.pair (n,b) := by
    cases b
    · exact h₁
    exact h₂
  intro hb
  have he := hh hb
  rw [swap_apply] at he
  have hf := (Prod.mk.inj (U.pair.injective he)).2
  cases b <;> contradiction

end Detector
end QGCT.Uniform.Level
