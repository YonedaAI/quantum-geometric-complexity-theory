module

public import QGCT.BooleanSemantics.MatrixRank
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Ring

/-!
# First and second moments for an arbitrary directed cut

We count nondiagonal arcs. The second-moment bound subtracts conflicts at a
common tail and at a common head, then applies Cauchy–Schwarz to both degree
sequences. Retaining these subtractions lets a quadratic binomial estimate
suffice for the rank and rectangle bounds.
-/

@[expose] public section

noncomputable section

namespace QGCT.BooleanSemantics

open Equiv Finset

variable {m : ℕ} {D : Finset (Fin (m * m))}

abbrev Arc (m : ℕ) := Fin m × Fin m

/-- The nondiagonal coordinates of the first party. -/
def activeArcs (D : Finset (Fin (m * m))) : Finset (Arc m) :=
  univ.filter (fun e => e.1 ≠ e.2 ∧ finProdFinEquiv e ∈ D)

/-- Each party sees exactly half of the nondiagonal arcs. Diagonal bits
can be placed on either side. -/
def Balanced (D : Finset (Fin (m * m))) : Prop :=
  2 * (activeArcs D).card = m * (m - 1)

@[simp] theorem mem_activeArcs {e : Arc m} :
    e ∈ activeArcs D ↔ e.1 ≠ e.2 ∧ finProdFinEquiv e ∈ D := by
  simp [activeArcs]

private theorem card_arc {i j : Fin m} (hne : i ≠ j) :
    #{σ ∈ cyclesOn univ | (σ : Perm (Fin m)) i = j} = (m - 2).factorial := by
  rw [card_cyclesOn_arc (mem_erase.mpr ⟨hne, mem_univ _⟩) (mem_univ _),
    card_cyclesOn, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  rfl

/-- Contracting the first arc leaves at most one prescribed arc in the
smaller cycle. Even if they are consecutive the same bound applies. -/
theorem card_two_arcs_le (hm : 3 ≤ m) {i j k l : Fin m}
    (hij : i ≠ j) (hik : i ≠ k) (hjl : j ≠ l) :
    #{σ ∈ cyclesOn univ | (σ : Perm (Fin m)) i = j ∧ σ k = l} ≤ (m - 3).factorial := by
  let U := (univ : Finset (Fin m)).erase j
  let u := if k = j then i else k
  have hu : u ∈ U := by
    unfold u U
    split_ifs with h <;> simp [h, hij]
  have hl : l ∈ U := mem_erase.mpr ⟨hjl.symm, mem_univ _⟩
  have hsmall : #{τ ∈ cyclesOn U | (τ : Perm (Fin m)) u = l} ≤ (m - 3).factorial := by
    have hU : U.card = m - 1 := by simp [U]
    by_cases hul : u = l
    · have he : {τ ∈ cyclesOn U | (τ : Perm (Fin m)) u = l} = ∅ := by
        apply eq_empty_of_forall_notMem
        intro τ hτ
        obtain ⟨hc, he⟩ := mem_filter.mp hτ
        have hnt : (U : Set (Fin m)).Nontrivial :=
          nontrivial_coe.mpr (one_lt_card_iff_nontrivial.mp (by omega))
        exact (mem_cyclesOn.mp hc).1.apply_ne hnt hu (he.trans hul.symm)
      rw [he, card_empty]
      exact Nat.zero_le _
    · rw [card_cyclesOn_arc (mem_erase.mpr ⟨hul, hu⟩) hl, card_cyclesOn,
        card_erase_of_mem hl, hU]
      exact le_rfl
  refine le_trans (card_le_card_of_injOn (fun σ => σ * swap i j) ?_ ?_) hsmall
  · intro σ hσ
    obtain ⟨hc, he, he'⟩ := mem_filter.mp hσ
    refine mem_filter.mpr ⟨contract_mem_cyclesOn hc (mem_univ _) he, ?_⟩
    rw [Perm.mul_apply]
    have hswap : swap i j u = k := by
      unfold u
      split_ifs with h
      · rw [swap_apply_left, h]
      · exact swap_apply_of_ne_of_ne hik.symm h
    rwa [hswap]
  · exact fun _ _ _ _ e => mul_right_cancel e

private def occ (σ : Perm (Fin m)) (e : Arc m) : ℕ := if σ e.1 = e.2 then 1 else 0

private theorem sum_occ_eq (hm : 2 ≤ m) (D : Finset (Fin (m * m)))
    {σ : Perm (Fin m)} (hσ : σ ∈ cyclesOn univ) :
    ∑ e ∈ activeArcs D, occ σ e = (tails D σ).card := by
  unfold occ
  rw [sum_boole, Nat.cast_id]
  have hnt : (Set.univ : Set (Fin m)).Nontrivial := by
    rw [← coe_univ, nontrivial_coe, ← one_lt_card_iff_nontrivial, card_univ, Fintype.card_fin]
    exact hm
  symm
  apply card_bij (fun i _ => (i, σ i))
  · intro i hi
    exact mem_filter.mpr ⟨mem_activeArcs.mpr
      ⟨((mem_cyclesOn_univ.mp hσ).apply_ne hnt (Set.mem_univ i)).symm, mem_tails.mp hi⟩, rfl⟩
  · exact fun _ _ _ _ e => congrArg Prod.fst e
  · rintro ⟨i, j⟩ h
    obtain ⟨ha, he⟩ := mem_filter.mp h
    change σ i = j at he
    subst j
    exact ⟨i, mem_tails.mpr (mem_activeArcs.mp ha).2, rfl⟩

/-- The first moment, before dividing by the number of cycles. -/
theorem sum_tails_card (hm : 2 ≤ m) (D : Finset (Fin (m * m))) :
    ∑ σ ∈ cyclesOn univ, (tails D σ).card = (activeArcs D).card * (m - 2).factorial := by
  rw [← sum_congr (s₁ := cyclesOn univ) rfl (fun σ hσ => sum_occ_eq hm D hσ), sum_comm]
  have he (e) (he : e ∈ activeArcs D) :
      ∑ σ ∈ cyclesOn univ, occ σ e = (m - 2).factorial := by
    unfold occ
    rw [sum_boole, Nat.cast_id, card_arc (mem_activeArcs.mp he).1]
  rw [sum_congr rfl he, sum_const, smul_eq_mul]

private theorem pair_estimate (hm : 3 ≤ m) {e : Arc m} (he : e.1 ≠ e.2) (f : Arc m) :
    (∑ σ ∈ cyclesOn univ, occ σ e * occ σ f) +
      ((if f.1 = e.1 then 1 else 0) + (if f.2 = e.2 then 1 else 0)) * (m - 3).factorial ≤
    (m - 3).factorial + if f = e then (m - 2).factorial + (m - 3).factorial else 0 := by
  have hpair : (∑ σ ∈ cyclesOn univ, occ σ e * occ σ f) =
      #{σ ∈ cyclesOn univ | (σ : Perm (Fin m)) e.1 = e.2 ∧ σ f.1 = f.2} := by
    simp only [occ, ite_mul, one_mul, zero_mul, ← ite_and, sum_boole, Nat.cast_id]
  rw [hpair]
  by_cases h : f = e
  · subst f
    simp only [and_self, card_arc he, ite_true]
    omega
  rw [ite_eq_right h, add_zero]
  by_cases ht : f.1 = e.1
  · have hh : f.2 ≠ e.2 := fun h' => h (Prod.ext ht h')
    have hno (σ : Perm (Fin m)) : ¬ (σ e.1 = e.2 ∧ σ f.1 = f.2) := by
      rintro ⟨h₁, h₂⟩
      exact hh (h₂.symm.trans ((congrArg σ ht).trans h₁))
    simp only [hno]
    simp [ht, hh]
  by_cases hh : f.2 = e.2
  · have hno (σ : Perm (Fin m)) : ¬ (σ e.1 = e.2 ∧ σ f.1 = f.2) := by
      rintro ⟨h₁, h₂⟩
      exact ht (σ.injective (h₂.trans (hh.trans h₁.symm)))
    simp only [hno]
    simp [ht, hh]
  simpa only [ite_eq_right ht, ite_eq_right hh, zero_add, zero_mul, add_zero] using
    card_two_arcs_le hm he (Ne.symm ht) (Ne.symm hh)

private theorem degree_sum_lower (S : Finset (Arc m)) (p : Arc m → Fin m) :
    S.card ^ 2 ≤ m * ∑ e ∈ S, ∑ f ∈ S, if p f = p e then 1 else 0 := by
  let d (i : Fin m) := #{e ∈ S | p e = i}
  have hs : S.card = ∑ i, d i :=
    card_eq_sum_card_fiberwise (s := S) (t := univ) (f := p) (fun _ _ => mem_univ _)
  have he : ∑ e ∈ S, ∑ f ∈ S, (if p f = p e then 1 else 0 : ℕ) = ∑ i, d i ^ 2 := by
    simp only [sum_boole, Nat.cast_id]
    change ∑ e ∈ S, d (p e) = _
    rw [← sum_fiberwise S p (fun e => d (p e))]
    apply sum_congr rfl
    intro i _
    have hc : ∀ e ∈ S.filter (fun e => p e = i), d (p e) = d i :=
      fun _ he => congrArg d (mem_filter.mp he).2
    rw [sum_congr rfl hc, sum_const, smul_eq_mul, sq]
  rw [he, hs]
  simpa only [card_univ, Fintype.card_fin, Nat.cast_id] using
    (sq_sum_le_card_mul_sum_sq (s := univ) (f := d))

private theorem sum_pair_occ (hm : 2 ≤ m) (D : Finset (Fin (m * m))) :
    (∑ e ∈ activeArcs D, ∑ f ∈ activeArcs D, ∑ σ ∈ cyclesOn univ, occ σ e * occ σ f) =
    ∑ σ ∈ cyclesOn univ, (tails D σ).card ^ 2 := by
  rw [← sum_congr (s₁ := cyclesOn univ) rfl
    (fun σ hσ => congrArg (fun k => k ^ 2) (sum_occ_eq hm D hσ))]
  simp only [sq, sum_mul, mul_sum]
  rw [sum_comm (s := cyclesOn _)]
  apply sum_congr rfl
  intro e _
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => Nat.mul_comm _ _

/-- Cauchy–Schwarz subtracts the conflicts between arcs with a common
tail and with a common head. -/
theorem sum_tails_sq_bound (hm : 3 ≤ m) (D : Finset (Fin (m * m))) :
    m * (∑ σ ∈ cyclesOn univ, (tails D σ).card ^ 2) +
      2 * (activeArcs D).card ^ 2 * (m - 3).factorial ≤
    m * (activeArcs D).card *
      ((m - 2).factorial + ((activeArcs D).card + 1) * (m - 3).factorial) := by
  let S := activeArcs D
  let h (e : Arc m) (he : e ∈ S) := sum_le_sum (s := S)
    (fun f _ => pair_estimate hm (mem_activeArcs.mp he).1 f)
  have hs := sum_le_sum (s := S) h
  simp only [sum_add_distrib, ← sum_mul, sum_const, smul_eq_mul, sum_ite_eq', sum_ite_mem,
    inter_self] at hs
  have hc := Nat.add_le_add (degree_sum_lower S Prod.fst) (degree_sum_lower S Prod.snd)
  rw [← two_mul, ← mul_add] at hc
  rw [← sum_pair_occ (by omega : 2 ≤ m) D]
  refine le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _) ?_
  refine le_trans ?_ (le_trans (Nat.mul_le_mul_left m hs) ?_)
  · exact le_of_eq (by ring)
  · exact le_of_eq (by unfold S; ring)

end QGCT.BooleanSemantics
