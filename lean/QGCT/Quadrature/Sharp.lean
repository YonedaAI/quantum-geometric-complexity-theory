module

public import QGCT.Quadrature.HalfRule

/-!
# Optimal exact costs with one order and two distinct first labels
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Quadrature

variable {J : Type*} [LinearOrder J] [Fintype J]
open Langlands.Arithmetic
variable {W : Finset J} {m c : Finset J → ℂ} {a b : J} {p : ℕ}

omit [Fintype J] in
theorem half_support (_ha : a ∈ W) :
    support W (halfRule W a) = W.powerset.filter fun S => a ∈ S := by
  ext S
  by_cases h : a ∈ S <;> simp [support,halfRule,h]

omit [Fintype J] in
theorem half_size (ha : a ∈ W) :
    (support W (halfRule W a)).card = 2 ^ (W.card - 1) := by
  rw [half_support ha,card_filter]
  conv_lhs => rw [← insert_erase ha,sum_powerset_insert (notMem_erase a W)]
  have he (U : Finset J) (hu : U ∈ (W.erase a).powerset) :
      (if a ∈ U then (1:ℕ) else 0) = 0 := by
    have hn : a ∉ U := fun h => (mem_erase.mp (mem_powerset.mp hu h)).1 rfl
    simp [hn]
  rw [sum_eq_zero he]
  simp [card_erase_of_mem ha]

theorem Fixed.contains {b : ℂ} (h : Fixed W b c) (hw : W.Nonempty) :
    support W (halfRule W (W.min' hw)) ⊆ support W c := by
  rw [half_support (min'_mem W hw)]
  intro S hS
  obtain ⟨hs,he⟩ := mem_filter.mp hS
  refine mem_filter.mpr ⟨hs,?_⟩
  rw [increment_forces (min'_mem W hw) (h.increment hw) (mem_powerset.mp hs) he]
  simp

theorem linear_lower (h : Fixed W 0 c) (hw : W.Nonempty) :
    2 ^ (W.card - 1) + 1 ≤ (support W c).card := by
  have ha := min'_mem W hw
  rw [← half_size ha]
  apply Nat.succ_le_of_lt
  apply card_lt_card
  refine ⟨h.contains hw,fun he => ?_⟩
  rw [half_support ha] at he
  have eq : ∀ S ∈ W.powerset, c S = halfRule W (W.min' hw) S := by
    intro S hs
    by_cases hi : W.min' hw ∈ S
    · rw [increment_forces ha (h.increment hw) (mem_powerset.mp hs) hi,halfRule,ite_eq_left hi]
    · rw [halfRule,ite_eq_right hi]
      exact not_ne_iff.mp fun hne => hi (mem_filter.mp (he (mem_filter.mpr ⟨hs,hne⟩))).2
  have H := h [] (by simp) (by simp)
  rw [sum_congr rfl (fun S hs => congrArg (· * traceAt W [] S) (eq S hs))] at H
  have H' := half_exact hw [] (by simp) (by simp)
  norm_num at H H'
  rw [H] at H'
  norm_num at H'

theorem empty_trace (L : List J) (hl : L.Pairwise (· < ·)) (hu : L.toFinset ⊆ W) :
    traceAt W L ∅ = W.card := by
  have e : tails (parity ∅) L = L.length := by
    clear hl hu
    induction L with
    | nil => simp [tails]
    | cons i L ih => simp [tails,parity,walsh,ih,add_comm]
  rw [traceAt,expression,e]
  have hn : L.Nodup := hl.imp fun hh => ne_of_lt hh
  have he : (W \ L.toFinset).card + L.length = W.card := by
    simpa [List.toFinset_card_of_nodup hn] using card_sdiff_add_card_eq_card hu
  simp only [parity,walsh,prod_empty,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast (add_comm _ _).trans he

def linearRule (W : Finset J) (a : J) (S : Finset J) : ℂ :=
  halfRule W a S + if S = ∅ then (1/2 : ℂ) / W.card else 0

theorem sharp (hw : W.Nonempty) :
    Fixed W 0 (linearRule W (W.min' hw)) ∧
      (support W (linearRule W (W.min' hw))).card = 2 ^ (W.card - 1) + 1 := by
  have hs : Fixed W 0 (linearRule W (W.min' hw)) := by
    intro L hl hu
    have hn : (W.card : ℂ) ≠ 0 := by exact_mod_cast (card_pos.mpr hw).ne'
    simp only [linearRule,add_mul,sum_add_distrib,ite_mul,zero_mul,sum_ite_eq',
      empty_mem_powerset, ↓reduceIte,zero_add,empty_trace L hl hu,div_mul_cancel₀ _ hn]
    rw [add_comm]
    exact half_exact hw L hl hu
  refine ⟨hs,le_antisymm ?_ (linear_lower hs hw)⟩
  have hu : support W (linearRule W (W.min' hw)) ⊆ insert ∅ (support W (halfRule W (W.min' hw))) := by
    intro S hS
    by_cases he : S = ∅
    · exact mem_insert.mpr (.inl he)
    apply mem_insert.mpr
    right
    simpa [support,linearRule,he] using hS
  exact (card_le_card hu).trans ((card_insert_le _ _).trans (by rw [half_size (min'_mem _ hw)]))
end QGCT.Quadrature
