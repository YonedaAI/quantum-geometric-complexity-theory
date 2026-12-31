module

public import QGCT.Gap.PeriodRealize

/-!
# Subtracting an integral common component

The same fitting component supplies a cover and a packing
with equal value. Subtracting it leaves a feasible integral
pair at the smaller demand, with the same total gap.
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

variable {z : κ → ℝ} {q : ι ⊕ κ → ℝ}

theorem residual_integer {α : Type} {x z : α → ℝ} {u U : α → ℕ}
    (hm : m < N) (hx : ∀ i, (u i:ℝ) = N*x i) (hz : ∀ i, (U i:ℝ) = m*z i)
    (h : ∀ i, 0 ≤ residual N m x z i) :
    (∀ i, U i ≤ u i) ∧ ∀ i, ((u i-U i : ℕ):ℝ) = (N-m : ℕ)*residual N m x z i := by
  have hp : (m:ℝ) < N := Nat.cast_lt.mpr hm
  have he (i) : (N-m : ℕ)*residual N m x z i = (u i:ℝ)-U i := by
    rw [Nat.cast_sub hm.le,residual,Pi.smul_apply,smul_eq_mul,← mul_assoc,
      mul_inv_cancel₀ (sub_pos.mpr hp).ne',one_mul,Pi.sub_apply,
      Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,hx,hz]
  have ht (i) : U i ≤ u i := Nat.cast_le.mp (sub_nonneg.mp
    ((mul_nonneg (Nat.cast_nonneg _) (h i)).trans_eq (he i)))
  exact ⟨ht,fun i => by rw [he,Nat.cast_sub (ht i)]⟩

theorem Realization.subtract (h : Realization E N x w u v)
    (g : Realization E m z q U V) (hp : Pairing (row E) rhs 1 z q) (hl : m < N)
    (hf : ∀ i, m*profile (row E) rhs z q i ≤ N*profile (row E) rhs x w i) :
    ∃ x' w', Realization E (N-m) x' w' (u-U) (v-V) ∧
      (∑ j, u j) = (∑ j, U j) + ∑ j, (u-U) j ∧
      (∑ i, v i) = (∑ i, V i) + ∑ i, (v-V) i := by
  have hc := h.valid.subtract hp (Nat.cast_lt.mpr hl) (fun i => sub_nonneg.mpr (hf i))
  obtain ⟨hu,he⟩ := residual_integer hl h.primal g.primal
    (nonneg E _ hc.feasible)
  have hd (i) : (v i:ℝ) = N*(w ∘ Sum.inl) i := h.dual i
  have hg (i) : (V i:ℝ) = m*(q ∘ Sum.inl) i := g.dual i
  obtain ⟨hv,hh⟩ := residual_integer hl hd hg (fun i => hc.pos (.inl i))
  refine ⟨_,_,⟨hc,he,hh⟩,?_,?_⟩
  · rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => (Nat.add_sub_of_le (hu i)).symm
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => (Nat.add_sub_of_le (hv i)).symm

def threshold (E : ι → Finset κ) (H : ℕ) :=
  squareBound E * H + (width E+1) * Nat.sqrt (squareBound E)

structure Decomposition [DecidableEq κ] (E : ι → Finset κ) (N m : ℕ)
    (u : κ → ℕ) (v : ι → ℕ) (U : κ → ℕ) (V : ι → ℕ) : Prop where
  cover : Demand E m U
  pack : Fits E m V
  equal : ∑ j, U j = ∑ i, V i
  rest : Demand E (N-m) (u-U)
  left : Fits E (N-m) (v-V)
  split_u : (∑ j, u j) = (∑ j, U j) + ∑ j, (u-U) j
  split_v : (∑ i, v i) = (∑ i, V i) + ∑ i, (v-V) i

theorem drop [DecidableEq κ] {H : ℕ} (h : Realization E N x w u v)
    (hz : ∀ j ∈ inactive E, u j = 0)
    (hg : (∑ j, u j) ≤ (∑ i, v i) + H) (ht : threshold E H < N) :
    ∃ m : ℕ, 0 < m ∧ m ≤ Nat.sqrt (squareBound E) ∧ m < N ∧
      ∃ U V, Decomposition E N m u v U V := by
  have hN : 0 < N := Nat.zero_lt_of_lt ht
  have hp : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hn (i) : (E i).Nonempty := by
    by_contra he
    have := h.demand i
    rw [not_nonempty_iff_eq_empty.mp he,sum_empty] at this
    omega
  have hx (j) (hj : j ∈ inactive E) : x j = 0 := by
    have he := h.primal j
    rw [hz j hj,Nat.cast_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left hp.ne'
  have he : N * gap rhs x w ≤ (H:ℝ) := by
    rw [h.amount,sub_le_iff_le_add']
    exact_mod_cast hg
  have hb : (squareBound E:ℝ)*H + ((width E:ℝ)+1)*Nat.sqrt (squareBound E) < N := by
    unfold threshold at ht
    exact_mod_cast ht
  obtain ⟨m,hm,hl,z,q,⟨hq,h₁,h₂⟩,hf⟩ :=
    (model E hn).peel (minimum_support E) (Nat.cast_nonneg H)
      h.valid (upper_support E x w hx) he hb
  have hm' : m < N := hl.trans_lt (lt_of_le_of_lt (by
    unfold threshold
    rw [Nat.add_mul,one_mul]
    omega) ht)
  choose U hu using h₁
  choose W hw using h₂
  let V := W ∘ Sum.inl
  have hv : Realization E m z q U V := ⟨⟨hq.feasible,hq.pos,hq.total⟩,hu,fun i => hw _⟩
  obtain ⟨_,_,hr,hp',hs⟩ := h.subtract hv hq hm' hf
  exact ⟨m,hm,hl,hm',U,V,hv.demand,hv.fits,hv.equal hq,hr.demand,hr.fits,hp',hs⟩

end Incidence

end QGCT.Gap.Cover.Determinants
