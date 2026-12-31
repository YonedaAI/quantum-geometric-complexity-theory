module

public import QGCT.Masking.ProbeSelection

/-!
# A uniform list-length bound at every moment order

Each tensor pool is replaced by scalar probes of length at most
four times its cardinality. The factor in the number of queries
is exponential in n alone, independently of the moment order.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter

namespace Positions.Scalar

variable {n t : ℕ}

theorem bounded_scalarize (F : Family n) (t : ℕ) :
    ∃ Q : Collection n, Q.card ≤ F.card * boundedCount n ∧
      (∀ q ∈ Q, ∃ U ∈ F, q.1 ≤ 4*U.card ∧ support q ⊆ U) ∧
      ∀ f g, Same Q t f g ↔ Measured F t f g := by
  classical
  choose Q hq hs he using fun U : Pool n => select_pool U t
  let P := F.biUnion Q
  have hh (q : Query n) (hp : q ∈ P) :
      ∃ U ∈ F, q.1 ≤ 4*U.card ∧ support q ⊆ U := by
    obtain ⟨U,hu,h⟩ := mem_biUnion.mp hp
    exact ⟨U,hu,hs U q h⟩
  refine ⟨P,card_biUnion_le.trans ?_,hh,fun f g => ⟨?_,?_⟩⟩
  · simpa using sum_le_sum (s := F) fun U _ => hq U
  · intro hm U hu
    exact he U f g fun q h => hm q (mem_biUnion.mpr ⟨U,hu,h⟩)
  intro hm q hp
  obtain ⟨U,hu,_,h⟩ := hh q hp
  exact value_eq hm hu h

theorem boundedCount_le (hn : 1 ≤ n) : boundedCount n ≤ 2^(12*n) := by
  apply (Nat.mul_le_mul (draws_le hn) (Nat.pow_le_pow_left (by decide : 5 ≤ 2^3) (n+2))).trans
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem bounded_select {a h : ℕ → ℕ} {P : Pools} (hw : Within a h P) (t : ℕ → ℕ) :
    ∃ Q : Menus, Counted a Q ∧
      (∀ᶠ n in atTop, ∀ q ∈ Q n, q.1 ≤ 4*2^(n-h n)) ∧
      ∀ n f g, Same (Q n) (t n) f g ↔ Measured (P n) (t n) f g := by
  obtain ⟨⟨A,hA⟩,hc⟩ := hw
  choose Q hq hs he using fun n => bounded_scalarize (P n) (t n)
  refine ⟨Q,⟨A+12,?_⟩,?_,he⟩
  · filter_upwards [hA,eventually_ge_atTop 1] with n hn h1
    apply ((hq n).trans (Nat.mul_le_mul hn (boundedCount_le h1))).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by nlinarith)
  filter_upwards [hc] with n hn
  intro q hq'
  obtain ⟨U,hu,h,_⟩ := hs n q hq'
  exact h.trans (Nat.mul_le_mul_left _ (hn U hu))

end Positions.Scalar

end QGCT.Masking
