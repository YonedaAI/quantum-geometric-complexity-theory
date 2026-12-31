module

public import QGCT.Masking.QueryPairsGraph

/-!
# Exact switch spanning up to order n−1

A cycle concentrated on one injective tuple and the empty list has
a primitive avoiding every diagonal. Reading off singleton direction
lists expresses the point mass as a sum of invariant functions that
are supported on disjoint pair systems.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open scoped Classical

namespace Coherent.Pairs

open Chain

variable {n k : ℕ} {F : System n k}

def diagonals (k : ℕ) := (univ : Finset (Fin k)).offDiag

theorem no_fixed (a : Dir n) (x : BitString n) : shift a.val x ≠ x := by
  intro he
  have hh := congrArg (shift x) he
  rw [shift_comm a.val x,shift_twice,shift_self] at hh
  exact a.property hh

theorem Stable.separated (h : Stable F) (hd : Avoids F (diagonals k))
    (a : Dir n) (x : Tuple n k) (hx : F x [a] ≠ 0) : Separated a.val x := by
  rintro ⟨i,u⟩ ⟨j,v⟩ he
  by_cases hij : i = j
  · subst j
    cases u <;> cases v <;> simp [pair,no_fixed,Ne.symm (no_fixed a (x i))] at he ⊢
  have hm (i : Fin k) (b : Bool) : Related [a] (pair a.val x (i,b)) (x i) :=
    related_move (List.mem_singleton_self _) (fun _ => b) x i
  have hp : (i,j) ∈ diagonals k := mem_offDiag.mpr ⟨mem_univ _,mem_univ _,hij⟩
  exact (hx (hd.related h x hp ((hm i u).symm.trans (by rw [he]; exact hm j v)))).elim

def delta (x : Tuple n k) : System n k :=
  fun y => if y = x then Finsupp.single [] 1 else 0

theorem delta_stable (x : Tuple n k) : Stable (delta x) := by
  intro L a ha e y
  have hl : L ≠ [] := by rintro rfl; contradiction
  unfold delta
  split <;> split <;> simp [Finsupp.single_eq_of_ne hl]

theorem delta_avoids {x : Tuple n k} (hx : Function.Injective x) :
    Avoids (delta x) (diagonals k) := by
  intro y p hp he
  exact ite_eq_right (by rintro rfl; exact (mem_offDiag.mp hp).2.2 (hx he))

theorem delta_cycle (x : Tuple n k) : Cycle (delta x) := by
  intro y
  unfold delta
  split <;> simp [faces]

theorem split_delta (hn : k < n) {x : Tuple n k} (hx : Function.Injective x) :
    ∃ v : Dir n → Tuple n k → ℂ,
      (∀ a e y, v a (move a.val e y) = v a y) ∧
      (∀ a y, v a y ≠ 0 → Separated a.val y) ∧
      ∀ y, ∑ a, v a y = if y = x then 1 else 0 := by
  obtain ⟨G,hG,hd,hb⟩ := exact_graph hn (diagonals k) _ (delta_stable x) (delta_avoids hx)
    (delta_cycle x)
  refine ⟨fun a y => G y [a],fun a e y => hG [a] a (List.mem_singleton_self _) e y,
    hG.separated hd,?_⟩
  intro y
  rw [← at_nil,hb]
  by_cases h : y = x <;> simp [delta,h]

theorem orthogonal {A : Tuple n k → ℂ} (a : Dir n) (v : Tuple n k → ℂ)
    (hv : ∀ e y, v (move a.val e y) = v y) (hs : ∀ y, v y ≠ 0 → Separated a.val y)
    (h : ∀ x, Separated a.val x → ∑ e, A (move a.val e x) = 0) :
    ∑ x, A x * v x = 0 := by
  have he (e : BitString k) : ∑ x, A (move a.val e x) * v x = ∑ x, A x * v x := by
    apply Fintype.sum_equiv ((move_twice a.val e).toPerm _)
    intro x
    exact congrArg (A (move a.val e x) * ·) (hv e x).symm
  have hz : ∑ e : BitString k, ∑ x, A (move a.val e x) * v x = 0 := by
    rw [sum_comm]
    apply sum_eq_zero
    intro x _
    rw [← sum_mul]
    by_cases hx : v x = 0
    · rw [hx,mul_zero]
    rw [h x (hs x hx),zero_mul]
  simp_rw [he] at hz
  rw [sum_const,card_univ,nsmul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by positivity)

theorem exact_zero (hn : k < n) {A : Tuple n k → ℂ}
    (h : ∀ a x, Separated a x → ∑ e, A (move a e x) = 0)
    {x : Tuple n k} (hx : Function.Injective x) : A x = 0 := by
  obtain ⟨v,hv,hs,he⟩ := split_delta hn hx
  have hh : ∑ a, ∑ y, A y * v a y = 0 :=
    sum_eq_zero fun a _ => orthogonal a (v a) (hv a) (hs a) (h _)
  rw [sum_comm] at hh
  simp_rw [← mul_sum,he] at hh
  simpa using hh

end Coherent.Pairs

end QGCT.Masking
