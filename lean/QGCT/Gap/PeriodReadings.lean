module

public import QGCT.Gap.PeriodPartial
public import QGCT.Gap.PeriodLaws

/-!
# Independent primal and dual scales

A normalized integer cover gives a feasible primal reading.
A normalized integer packing at any other scale gives a feasible
dual reading. Their losses add after rescaling.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Determinants

open scoped Classical Matrix
open Matrix Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n m b N : ℕ} {F : Family n}

open Incidence

variable {a : ℕ} {x : Pair n → ℝ} {w : F ⊕ Pair n → ℝ}
variable {u U : Pair n → ℕ} {v V : F → ℕ}

structure Reading (F : Family n) (a : ℕ) (x : Pair n → ℝ) (w : F ⊕ Pair n → ℝ)
    (u : Pair n → ℕ) (v : F → ℕ) : Prop extends Realization (edges F) a x w u v where
  inactive : ∀ j ∈ Incidence.inactive (edges F), x j = 0
  paid : batchCost (outputs F) a = a*F.card + ∑ D, u D
  earned : payment (outputs F) a = a*F.card + ∑ i, v i
  scale : 0 < a

theorem reading (F : Family n) (ha : 0 < a) :
    ∃ x w u v, Reading F a x w u v := by
  obtain ⟨u,hu,hz,he⟩ := optimum_cover F a
  obtain ⟨v,hv,hp⟩ := optimum_pack F a
  obtain ⟨x,w,hr⟩ := realize ha hu hv
  refine ⟨x,w,u,v,hr,?_,he,hp,ha⟩
  intro j hj
  have hs := hr.primal j
  rw [hz j hj,Nat.cast_zero] at hs
  exact (mul_eq_zero.mp hs.symm).resolve_left (Nat.cast_pos.mpr ha).ne'

namespace Reading

variable (h : Reading F a x w u v)
include h

theorem above : 1 ⬝ᵥ x = maximumPrice (outputs F) - F.card + excess (outputs F) a/a := by
  have hu : ((∑ j, u j : ℕ):ℝ) = a * (1 ⬝ᵥ x) := by
    simp only [dotProduct,Pi.one_apply,one_mul,Nat.cast_sum,h.primal,mul_sum]
  have hp : (a:ℝ) ≠ 0 := (Nat.cast_pos.mpr h.scale).ne'
  rw [excess,h.paid,Nat.cast_add,Nat.cast_mul,hu]
  field_simp
  ring

theorem below : w ⬝ᵥ rhs = maximumPrice (outputs F) - F.card - shortfall (outputs F) a/a := by
  have hv : ((∑ i, v i : ℕ):ℝ) = a * (w ⬝ᵥ rhs) := by
    rw [rhs_eq]
    simp only [Nat.cast_sum,h.dual,mul_sum]
  have hp : (a:ℝ) ≠ 0 := (Nat.cast_pos.mpr h.scale).ne'
  rw [shortfall,h.earned,Nat.cast_add,Nat.cast_mul,hv]
  field_simp
  ring

theorem mixed {z : Pair n → ℝ} {q : F ⊕ Pair n → ℝ} (g : Reading F b z q U V) :
    Contest (row (edges F)) rhs x q ∧
    gap rhs x q = excess (outputs F) a/a + shortfall (outputs F) b/b :=
  ⟨⟨h.valid.feasible,g.valid.pos,g.valid.total⟩,by rw [gap,h.above,g.below]; ring⟩

end Reading

theorem partial_exact (r : Partial (edges F) N m x w U V) :
    defect (outputs F) m = 0 ∧
      batchCost (outputs F) m = m*F.card + ∑ j, U j ∧
      payment (outputs F) m = m*F.card + ∑ i, V i := by
  have := cover_bound r.cover
  have := price_bound r.pack
  have := r.equal
  have := defect_spec (outputs F) m
  omega


theorem paid_rest {q : F ⊕ Pair n → ℝ} (h : Reading F N x q u v)
    (r : Partial (edges F) N m x w U V) (hm : m < N) :
    excess (outputs F) (N-m) = excess (outputs F) N := by
  obtain ⟨hz,he,_⟩ := partial_exact r
  obtain ⟨hu,hs⟩ := r.primal _ h.primal
  have ha : batchCost (outputs F) (N-m) + batchCost (outputs F) m =
      batchCost (outputs F) N := by
    have ht := batchCost_subadd (outputs F) (N-m) m
    rw [Nat.sub_add_cancel hm.le] at ht
    have := cover_bound hu
    have := h.paid
    have : (N-m)*F.card + m*F.card = N*F.card := by rw [← add_mul,Nat.sub_add_cancel hm.le]
    omega
  have hx := ((defect_exact F m 0).mp hz).1
  rw [Spectrum.ExactAt,Polarity.reserve_original] at hx
  unfold excess
  rw [← ha,Nat.cast_add,hx,Nat.cast_sub hm.le]
  ring

theorem earned_rest {z : Pair n → ℝ} (h : Reading F N z w u v)
    (r : Partial (edges F) N m x w U V) (hm : m < N) :
    shortfall (outputs F) (N-m) = shortfall (outputs F) N := by
  obtain ⟨hz,_,he⟩ := partial_exact r
  obtain ⟨hv,hs⟩ := r.dual _ h.dual
  have ha : payment (outputs F) (N-m) + payment (outputs F) m =
      payment (outputs F) N := by
    have ht := payment_superadd (outputs F) (N-m) m
    rw [Nat.sub_add_cancel hm.le] at ht
    have := price_bound hv
    have := h.earned
    have : (N-m)*F.card + m*F.card = N*F.card := by rw [← add_mul,Nat.sub_add_cancel hm.le]
    omega
  have hx := (payment_exact _ _).mp ((defect_exact F m 0).mp hz).2
  unfold shortfall
  rw [← ha,Nat.cast_add,hx,Nat.cast_sub hm.le]
  ring

theorem mixed_drop {H : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hg : N*(excess (outputs F) a/a + shortfall (outputs F) b/b) ≤ (H:ℝ))
    (ht : cutoff F.card H < N) :
    ∃ m, 0 < m ∧ m ≤ radius F.card ∧ m < N ∧ defect (outputs F) m = 0 ∧
      (a = N → excess (outputs F) (N-m) = excess (outputs F) N) ∧
      (b = N → shortfall (outputs F) (N-m) = shortfall (outputs F) N) := by
  obtain ⟨x,w,u,v,h⟩ := reading F ha
  obtain ⟨z,q,U,V,g⟩ := reading F hb
  obtain ⟨hc,he⟩ := h.mixed g
  rw [← he] at hg
  rw [← threshold_eq] at ht
  obtain ⟨m,hm,hl,hn,_,_,r⟩ := partial_drop hc h.inactive hg ht
  rw [squareBound,period_size] at hl
  refine ⟨m,hm,hl,hn,(partial_exact r).1,?_,?_⟩
  · rintro rfl
    exact paid_rest h r hn
  rintro rfl
  exact earned_rest g r hn

end QGCT.Gap.Cover.Determinants
