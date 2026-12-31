module

public import QGCT.Gap.PeriodSplit

/-!
# One-sided integral subtraction

The two original optimizers may live at different scales.
Each side that is integral at the large demand admits
a feasible integral remainder at the smaller demand.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Determinants

open scoped Classical Matrix
open Matrix Finset

variable {ι κ : Type} [Fintype ι] [Fintype κ]

namespace Incidence

variable {E : ι → Finset κ}
variable {x : κ → ℝ} {y : ι → ℝ} {w : ι ⊕ κ → ℝ} {N m : ℕ}

variable {u U : κ → ℕ} {v V : ι → ℕ}

theorem projected_demand (h : Contest (row E) rhs x w)
    (hp : ∀ j, (u j:ℝ) = N*x j) : Demand E N u := by
  intro i
  have he := h.feasible (.inl i)
  rw [slack,apply_left,rhs,sub_nonneg] at he
  apply Nat.cast_le (α:=ℝ) |>.mp
  simp only [Nat.cast_sum,hp,← mul_sum]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) he

theorem projected_fits [DecidableEq κ] (h : Contest (row E) rhs x w)
    (hp : ∀ i, (v i:ℝ) = N*w (.inl i)) : Fits E N v := by
  intro j
  have he := congrFun h.total j
  rw [mix_eq,Pi.one_apply] at he
  have hf := (le_add_of_nonneg_right (h.pos _)).trans_eq he
  have hv (i) : (v i:ℝ) = N*(w ∘ Sum.inl) i := hp i
  exact Nat.cast_le.mp ((scaled_load hv E j).le.trans
    (mul_le_of_le_one_right (Nat.cast_nonneg _) hf))

structure Partial [DecidableEq κ] (E : ι → Finset κ) (N m : ℕ)
    (x : κ → ℝ) (w : ι ⊕ κ → ℝ) (U : κ → ℕ) (V : ι → ℕ) : Prop where
  cover : Demand E m U
  pack : Fits E m V
  equal : ∑ j, U j = ∑ i, V i
  primal : ∀ u : κ → ℕ, (∀ j, (u j:ℝ) = N*x j) →
    Demand E (N-m) (u-U) ∧ (∑ j, u j) = (∑ j, U j) + ∑ j, (u-U) j
  dual : ∀ v : ι → ℕ, (∀ i, (v i:ℝ) = N*w (.inl i)) →
    Fits E (N-m) (v-V) ∧ (∑ i, v i) = (∑ i, V i) + ∑ i, (v-V) i

theorem partial_drop [DecidableEq κ] {H : ℕ} (h : Contest (row E) rhs x w)
    (hx : ∀ j ∈ inactive E, x j = 0)
    (hg : N*gap rhs x w ≤ (H:ℝ)) (ht : threshold E H < N) :
    ∃ m : ℕ, 0 < m ∧ m ≤ Nat.sqrt (squareBound E) ∧ m < N ∧
      ∃ U V, Partial E N m x w U V := by
  have hn (i) : (E i).Nonempty := by
    by_contra he
    have hu := h.feasible (.inl i)
    rw [slack,apply_left,rhs,not_nonempty_iff_eq_empty.mp he,sum_empty] at hu
    norm_num at hu
  have hb : (squareBound E:ℝ)*H + ((width E:ℝ)+1)*Nat.sqrt (squareBound E) < N := by
    unfold threshold at ht
    exact_mod_cast ht
  obtain ⟨m,hm,hl,z,q,⟨hq,h₁,h₂⟩,hf⟩ :=
    (model E hn).peel (minimum_support E) (Nat.cast_nonneg H)
      h (upper_support E x w hx) hg hb
  have hm' : m < N := hl.trans_lt (lt_of_le_of_lt (by
    unfold threshold
    rw [Nat.add_mul,one_mul]
    omega) ht)
  choose U hu using h₁
  choose W hw using h₂
  let V := W ∘ Sum.inl
  have hv : Realization E m z q U V := ⟨⟨hq.feasible,hq.pos,hq.total⟩,hu,fun i => hw _⟩
  have hc := h.subtract hq (Nat.cast_lt.mpr hm') (fun i => sub_nonneg.mpr (hf i))
  refine ⟨m,hm,hl,hm',U,V,hv.demand,hv.fits,hv.equal hq,?_,?_⟩
  · intro u hp
    obtain ⟨hs,he⟩ := residual_integer hm' hp hu (nonneg E _ hc.feasible)
    refine ⟨projected_demand hc he,?_⟩
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => (Nat.add_sub_of_le (hs i)).symm
  intro v hp
  have hd (i) : (v i:ℝ) = N*(w ∘ Sum.inl) i := hp i
  have hq' (i) : (V i:ℝ) = m*(q ∘ Sum.inl) i := hv.dual i
  obtain ⟨hs,he⟩ := residual_integer hm' hd hq' (fun i => hc.pos (.inl i))
  refine ⟨projected_fits hc he,?_⟩
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => (Nat.add_sub_of_le (hs i)).symm

end Incidence

end QGCT.Gap.Cover.Determinants
