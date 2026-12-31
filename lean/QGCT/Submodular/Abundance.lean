module

public import QGCT.Submodular.Gates

/-!
# A single, high submodular price for almost all functions

No truth table is chosen at construction time. This is a counting
statement, with no assertion that the exceptional set can be avoided
by a specified language.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Balance

variable {n M L : ℕ} {v : Tables n → ℕ}

theorem paid_singleton {f : BooleanFunction n} (hf : f ∉ projections n) :
    paid {f} = {f} := by
  ext g
  simp only [paid, mem_sdiff, Set.mem_toFinset, Set.mem_singleton_iff, mem_singleton]
  exact ⟨fun h => h.1, fun h => ⟨h, h.symm ▸ hf⟩⟩

private lemma high_value (hM : 4 ≤ M) (hL : 1 ≤ L) {x y : ℕ}
    (hx : 4*(x-y) < M*(L*(2*M+1))) (hy : y ≤ 3) : x < L*M^2 := by
  have hu : 12 ≤ L * (M*(2*M-1)) := by
    have ht : 3 ≤ 2*M-1 := by omega
    exact le_trans (show 12 ≤ 1 * (4 * 3) from by decide)
      (Nat.mul_le_mul hL (Nat.mul_le_mul hM ht))
  rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, Nat.mul_one] at hu
  have hh : M*(L*(2*M+1))+12 ≤ 4*(L*M^2) := by
    have hr : 12 + L*M ≤ L*(M*(2*M)) := by omega
    linarith only [hr]
  omega

/-- At most n projections plus the information-theoretic exception count. -/
theorem High.unusual (h : High moves M L v) (hM : 4 ≤ M) (hL : 1 ≤ L) :
    (univ.filter fun f => 4*h.price.value {f} < M * (L*(2*M+1))).card ≤
      n + 2^(L*M^2) := by
  let T := univ.filter (fun s => v s < L*M^2)
  let F := univ.filter (fun f : BooleanFunction n => {f} ∈ T)
  have hF : F.card ≤ T.card := by
    apply card_le_card_of_injOn (fun f => ({f} : Tables n))
    · exact fun f hf => (mem_filter.mp hf).2
    · exact fun _ _ _ _ hh => singleton_inj.mp hh
  have hpr : (projections n).card ≤ n := card_image_le.trans (by simp)
  refine le_trans (card_le_card ?_) ((card_union_le (projections n) F).trans
    (Nat.add_le_add hpr (hF.trans (h.few _ le_rfl))))
  intro f hf
  by_cases hp : f ∈ projections n
  · exact mem_union_left _ hp
  apply mem_union_right
  have hl := high_value hM hL (x := v (paid {f})) (y := v ∅) (mem_filter.mp hf).2 h.base
  rw [paid_singleton hp] at hl
  exact mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _,hl⟩⟩

theorem abundance (n : ℕ) (hM : 4 ≤ M) (hL : 1 ≤ L)
    (h : 160 * (M+n)^2 ≤ 2^L) :
    ∃ p : SubmodPrice n (L*(2*M+1)),
      (univ.filter fun f => 4*p.value {f} < M*(L*(2*M+1))).card ≤ n + 2^(L*M^2) := by
  have hb : M ≤ 5*(M+n)^2 := by
    have hp : 0 < M+n := by omega
    exact le_trans (Nat.le_add_right _ n)
      ((show M+n ≤ (M+n)^2 from by rw [pow_two]; exact Nat.le_mul_of_pos_right _ hp).trans
        (Nat.le_mul_of_pos_left _ (by decide)))
  obtain ⟨v,hv⟩ := high_exists (moves (n := n)) (by omega : 1 ≤ 5*(M+n)^2) hb
    (fun s hs => branches s hs) (L := L) (by rw [← Nat.mul_assoc]; exact h)
  exact ⟨hv.price, hv.unusual hM hL⟩

end QGCT.Balance
