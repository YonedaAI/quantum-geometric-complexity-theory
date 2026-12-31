module

public import QGCT.BooleanSemantics.CycleCounts
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# The number of cyclic completions of a pair of blocks

Fix a block of tails and its block of heads. If a cycle realizes the pair,
there is an edge whose head is outside the tail block. Contracting such an
edge and summing over its possible tails yields the factorial bound. Applying
it in both orientations gives the estimate needed for arbitrary arc cuts.
-/

@[expose] public section

noncomputable section

namespace QGCT.BooleanSemantics

open Equiv Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U A B : Finset V} {σ : Perm V}

/-- A full cycle cannot preserve a nonempty proper subblock. -/
theorem exists_cycle_exit (hc : σ ∈ cyclesOn U) (hA : A ⊂ U) (hne : A.Nonempty) :
    ∃ j ∈ A.image σ, j ∉ A := by
  apply not_subset.mp
  intro hsub
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hy, hyA⟩ := (ssubset_iff_of_subset hA.1).mp hA
  have hpow (n : ℕ) : (σ ^ n) x ∈ A := by
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      exact hsub (mem_image_of_mem _ ih)
  obtain ⟨n, hn⟩ := ((mem_cyclesOn.mp hc).1.2 (hA.1 hx) hy).exists_nat_pow_eq
  exact hyA (hn ▸ hpow n)

private theorem card_predecessor_le (i j : V) (hi : i ∈ A) (hj : j ∉ A)
    (hA : A ⊆ U) :
    #{σ ∈ {σ ∈ cyclesOn U | A.image (σ : Perm V) = B} | σ.symm j = i} ≤
    #{σ ∈ cyclesOn (U.erase j) | (A.erase i).image (σ : Perm V) = B.erase j} := by
  apply card_le_card_of_injOn (fun σ => σ * swap i j)
  · intro σ hσ
    obtain ⟨hs, hi'⟩ := mem_filter.mp hσ
    obtain ⟨hc, him⟩ := mem_filter.mp hs
    have he : σ i = j := ((σ.symm_apply_eq).mp hi').symm
    refine mem_filter.mpr ⟨contract_mem_cyclesOn hc (hA hi) he, ?_⟩
    have hcongr : (A.erase i).image (σ * swap i j) = (A.erase i).image σ := by
      apply image_congr
      intro x hx
      obtain ⟨hxi, hxA⟩ := mem_erase.mp hx
      have hxj : x ≠ j := fun e => hj (e ▸ hxA)
      rw [Perm.mul_apply, swap_apply_of_ne_of_ne hxi hxj]
    rw [hcongr, image_erase σ.injective, him, he]
  · exact fun _ _ _ _ e => mul_right_cancel e

/-- The complement may be taken as the large block. The bound then saves
its size relative to the count of unconstrained permutations. -/
theorem card_cyclesOn_image_le (hA : A ⊆ U) (B : Finset V) :
    #{σ ∈ cyclesOn U | A.image (σ : Perm V) = B} ≤
      A.card.factorial * (U.card - A.card - 1).factorial := by
  induction A using Finset.strongInductionOn generalizing U B with
  | _ A ih =>
    by_cases hne : A.Nonempty
    · by_cases hfull : A = U
      · subst A
        refine (card_filter_le _ _).trans ?_
        rw [card_cyclesOn, Nat.sub_self, Nat.zero_sub, Nat.factorial_zero, mul_one]
        exact Nat.factorial_le (Nat.sub_le _ _)
      let S := {σ ∈ cyclesOn U | A.image (σ : Perm V) = B}
      by_cases hS : S.Nonempty
      · obtain ⟨σ, hσ⟩ := hS
        obtain ⟨hc, him⟩ := mem_filter.mp hσ
        obtain ⟨j, hj, hjA⟩ := exists_cycle_exit hc (ssubset_of_subset_of_ne hA hfull) hne
        have hjB : j ∈ B := him ▸ hj
        obtain ⟨x, hx, hxj⟩ := mem_image.mp hj
        have hjU : j ∈ U := hxj ▸ (mem_cyclesOn.mp hc).1.1.mapsTo (hA hx)
        have hm : Set.MapsTo (fun τ : Perm V => τ.symm j) S A := by
          intro τ hτ
          obtain ⟨i, hi, he⟩ := mem_image.mp ((mem_filter.mp hτ).2.symm ▸ hjB)
          change τ.symm j ∈ A
          rwa [τ.symm_apply_eq.mpr he.symm]
        have hbound (i : V) (hi : i ∈ A) :
            #{τ ∈ S | τ.symm j = i} ≤
            (A.card - 1).factorial * (U.card - A.card - 1).factorial := by
          apply (card_predecessor_le i j hi hjA hA).trans
          have hsub : A.erase i ⊆ U.erase j := by
            intro z hz
            have hza := (mem_erase.mp hz).2
            exact mem_erase.mpr ⟨fun he => hjA (he ▸ hza), hA hza⟩
          have h := ih _ (erase_ssubset hi) hsub (B.erase j)
          have hpos := card_pos.mpr hne
          rw [card_erase_of_mem hi, card_erase_of_mem hjU,
            show U.card - 1 - (A.card - 1) = U.card - A.card by omega] at h
          exact h
        change S.card ≤ _
        rw [card_eq_sum_card_fiberwise hm]
        apply (sum_le_card_nsmul _ _ _ hbound).trans
        have hpos := card_pos.mpr hne
        have he : A.card * (A.card - 1).factorial = A.card.factorial := by
          simpa only [show A.card - 1 + 1 = A.card by omega] using
            (Nat.factorial_succ (A.card - 1)).symm
        rw [smul_eq_mul, ← mul_assoc, he]
      · change S.card ≤ _
        rw [not_nonempty_iff_eq_empty.mp hS, card_empty]
        exact Nat.zero_le _
    · rw [not_nonempty_iff_eq_empty.mp hne, card_empty, Nat.factorial_zero, one_mul,
        Nat.sub_zero, ← card_cyclesOn]
      exact card_filter_le _ _

private theorem mul_card_cyclesOn_image_le (A B : Finset V) :
    (Fintype.card V - A.card) * (Fintype.card V).choose A.card *
      #{σ ∈ cyclesOn univ | A.image (σ : Perm V) = B} ≤ (Fintype.card V).factorial := by
  have h := card_cyclesOn_image_le (subset_univ A) B
  rw [card_univ] at h
  apply (Nat.mul_le_mul_left _ h).trans
  let u := Fintype.card V
  have hk : A.card ≤ u := A.card_le_univ
  have he : (u - A.card) * (u - A.card - 1).factorial ≤ (u - A.card).factorial := by
    cases u - A.card with
    | zero => simp
    | succ k => rw [Nat.factorial_succ k, Nat.add_sub_cancel]
  calc
    (u - A.card) * u.choose A.card * (A.card.factorial * (u - A.card - 1).factorial) =
      u.choose A.card * A.card.factorial * ((u - A.card) * (u - A.card - 1).factorial) := by ring
    _ ≤ u.choose A.card * A.card.factorial * (u - A.card).factorial := Nat.mul_le_mul_left _ he
    _ = u.factorial := Nat.choose_mul_factorial_mul_factorial hk

private theorem perm_image_compl (σ : Perm V) (A : Finset V) :
    Aᶜ.image σ = (A.image σ)ᶜ := by
  ext j
  obtain ⟨x, rfl⟩ := σ.surjective j
  simp [mem_image, σ.injective.eq_iff]

/-- At most a `2 / choose m k` fraction of the cycles realize a specified
pair of blocks of size `k`. No division or characteristic assumption is used. -/
theorem choose_mul_card_cyclesOn_image_le (A B : Finset V) :
    (Fintype.card V).choose A.card * #{σ ∈ cyclesOn univ | A.image (σ : Perm V) = B} ≤
      2 * (cyclesOn (univ : Finset V)).card := by
  have h := mul_card_cyclesOn_image_le A B
  have h' := mul_card_cyclesOn_image_le Aᶜ Bᶜ
  have hk := A.card_le_univ
  rw [card_compl, Nat.choose_symm hk, Nat.sub_sub_self hk] at h'
  simp only [perm_image_compl, compl_inj_iff] at h'
  let u := Fintype.card V
  let N := #{σ ∈ cyclesOn univ | A.image (σ : Perm V) = B}
  by_cases hu : u = 0
  · have h0 : A.card = 0 := Nat.eq_zero_of_le_zero (hu ▸ hk : A.card ≤ 0)
    rw [h0, Nat.choose_zero_right, one_mul]
    exact (card_filter_le _ _).trans (Nat.le_mul_of_pos_left _ (by decide))
  have hpos := Nat.pos_of_ne_zero hu
  have hs := Nat.add_le_add h h'
  rw [← add_mul, ← add_mul, Nat.sub_add_cancel hk, ← two_mul] at hs
  have he : u * (u - 1).factorial = u.factorial := by
    simpa only [show u - 1 + 1 = u by omega] using (Nat.factorial_succ (u - 1)).symm
  apply Nat.le_of_mul_le_mul_left _ hpos
  rw [card_cyclesOn, card_univ]
  calc
    u * (u.choose A.card * N) = u * u.choose A.card * N := by ring
    _ ≤ 2 * u.factorial := hs
    _ = u * (2 * (u - 1).factorial) := by rw [← he]; ring

end QGCT.BooleanSemantics
