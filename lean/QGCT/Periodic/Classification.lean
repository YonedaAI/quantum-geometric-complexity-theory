module

public import QGCT.Periodic.Tail
public import QGCT.Periodic.Exceptions

/-!
# Exact classification of joint dimension and order optimality

For all growing alphabet families the answer is independent of the
alphabet sizes. At every excluded length the smaller linear model can
be chosen with the minimum possible order.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Periodic


open Matrix

variable {A : Type*} [Fintype A] {x : A → ℕ} {L q n : ℕ}

theorem exchanged (hx : ∃ i, 1 < x i) (hq : 0 < q) (hn : 0 < n) (hd : q ∣ n)
    (hp : period L ∣ n) :
    ∃ r : ℕ, ∃ U : GL (Fin r) ℂ, U ^ n = 1 ∧ Fits x L U.val ∧
      (r : ℤ) = Nat.totient q + (Fintype.card (Space x L) : ℤ) - extent q L := by
  obtain ⟨r,U,hr,hu,he⟩ := (assembly x hq hd hp).matrix hn
  refine ⟨r,U,hu,?_,hr.trans (revised_size hx hq L)⟩
  intro d h hl
  rw [← Units.val_pow_eq_pow_val,he,revised_trace hx hq h hl,totals]
  push_cast
  rfl

theorem excluded (hL : 0 < L) (h : L ∉ permitted) :
    ∃ q, 0 < q ∧ q ∣ period L ∧ (Nat.totient q : ℤ) < extent q L := by
  by_cases hl : L = 24
  · subst L
    refine ⟨210,by decide,?_,by decide +kernel⟩
    have hd := Nat.lcm_dvd (dvd_period (by decide : 0 < 14) (by decide : 14 ≤ 24))
      (dvd_period (by decide : 0 < 15) (by decide : 15 ≤ 24))
    exact hd
  simp [permitted] at h
  have hj : 0 < L/5 := by omega
  have ha : 5*(L/5) ≤ L := by omega
  have hb : L < 6*(L/5) := by omega
  exact ⟨30*(L/5),by omega,conductor_strip hj ha,by have := saving_strip hj ha hb; omega⟩

theorem cheaper (hx : ∃ i, 1 < x i) (hL : 0 < L) (h : L ∉ permitted) :
    ∃ r : ℕ, ∃ U : GL (Fin r) ℂ, orderOf U = period L ∧ Fits x L U.val ∧
      r < Fintype.card (Space x L) := by
  obtain ⟨q,hq,hd,hs⟩ := excluded hL h
  obtain ⟨r,U,hu,hf,he⟩ := exchanged hx hq (period_pos L) hd (dvd_refl _)
  have hn := orderOf_dvd_of_pow_eq_one hu
  refine ⟨r,U,Nat.dvd_antisymm hn (hf.divides hx ?_ ?_),hf,by omega⟩
  · exact ne_zero_of_dvd_ne_zero (period_pos L).ne' hn
  · rw [← Units.val_pow_eq_pow_val,pow_orderOf_eq_one,Units.val_one]

theorem classification (hx : ∃ i, 1 < x i) :
    Efficient x L ↔ L = 0 ∨ L ∈ permitted := by
  constructor
  · intro h
    by_contra! hb
    obtain ⟨r,U,hu,hf,he⟩ := cheaper hx (Nat.pos_of_ne_zero hb.1) hb.2
    refine he.not_ge (h r (period L) U.val (period_pos _) ?_ hf)
    rw [← Units.val_pow_eq_pow_val,← hu,pow_orderOf_eq_one,Units.val_one]
  · rintro (rfl|h)
    · exact efficient_of_extents x (fun _ _ => by simp [extent])
    · exact short_efficient x h

end QGCT.Periodic
