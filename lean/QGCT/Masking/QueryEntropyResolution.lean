module

public import QGCT.Masking.QueryEntropyUpper

/-!
# Uniform resolution from linear to exponential circuit budgets

Put B equal to the circuit description bound plus n translation
bits, d equal to one plus the ceiling log of 2^n/B. Nonempty
one-sided certification is impossible at a small absolute multiple
of B/d. At ⌊4B/d⌋+1 queries one experiment rejects all translated
small circuits and achieves exponentially small mean loss.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter
open scoped Classical

namespace Coherent.Entropy

open Interpolation (bits)
open Witness

variable {n s q c : ℕ} {P : Type*} [PseudoMetricSpace P] {a b : P}
    {F : Finset (BooleanFunction n)}

def saving (n s : ℕ) := min (bits n s) (2^n - bits n s)

def calls (n s : ℕ) := 4*bits n s / gap n s + 1

theorem calls_bounds (hn : 16 ≤ n) (hs : n+1 ≤ s) (hu : bits n s ≤ 2^n) :
    4*bits n s ≤ gap n s*calls n s ∧ gap n s*calls n s ≤ 5*bits n s := by
  obtain ⟨hg,hg',_,hb⟩ := bounds hn hs hu
  unfold calls
  constructor
  · exact (Nat.lt_mul_div_succ _ hg).le
  rw [Nat.mul_succ]
  have hh := Nat.mul_div_le (4*bits n s) (gap n s)
  omega

theorem saving_pos (hn : 16 ≤ n) (hs : n+1 ≤ s) (hu : bits n s < 2^n) :
    0 < saving n s := by
  obtain ⟨_,_,_,hb⟩ := bounds hn hs hu.le
  unfold saving
  omega

theorem resolves (hab : 0 < dist a b) (hn : 16 ≤ n) (hs : n+1 ≤ s) (hu : bits n s ≤ 2^n) :
    Table.Resolving a b (Table.circuits n s) (calls n s) (saving n s) := by
  apply Table.resolving hab (Table.nonempty_classes (.inl (by omega))).1
  exact upper hn hs (min_le_left ..) (by unfold saving; omega)
    (calls_bounds hn hs hu).1 (Table.cloud_circuits_card ..)

theorem positive (h : Table.Resolving a b F q c) (hc : 0 < c) :
    ∃ E : Experiment n q, (∃ g, 0 < E.accept g) ∧ ∀ f ∈ F, E.accept f = 0 := by
  obtain ⟨E,he,_,hl⟩ := h.test
  refine ⟨E,?_,fun f hf => he f (own_cloud hf)⟩
  by_contra! hh
  have hz (g) := (hh g).antisymm (E.range g).1
  simp only [hz,sub_zero,sum_const,card_univ,nsmul_eq_mul,mul_one] at hl
  exact ((mul_lt_mul_of_pos_right (one_lt_pow₀ (by norm_num : (1:ℝ) < 2) hc.ne')
    (show (0:ℝ) < Fintype.card (BooleanFunction n) by positivity))).not_ge (by simpa using hl)

structure Order (a b : P) (n s C : ℕ) : Prop where
  lower : ∀ q (E : Experiment n q), (∃ g, 0 < E.accept g) →
    (∀ f, size f ≤ s → E.accept f = 0) → bits n s < C * gap n s * q
  full : ∀ q, C * gap n s * q ≤ bits n s → ∀ F, Table.circuits n s ⊆ F →
    (matrix F q).rank = #(masks n q)
  upper : Table.Resolving a b (Table.circuits n s) (calls n s) (saving n s)

theorem orders (hab : 0 < dist a b) : ∃ C : ℕ, 0 < C ∧ ∀ᶠ n in atTop,
    ∀ s, 6*n ≤ s → bits n s ≤ 2^n → Order a b n s C := by
  obtain ⟨C,hC,h⟩ := uniform_faces
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_ge_atTop 16] with n hh hn
  intro s hs hu
  refine ⟨?_,fun q hq _ hF => saturated (hh s hs hu q hq) hF,resolves hab hn (by omega) hu⟩
  intro q E hE he
  obtain ⟨g,hg⟩ := hE
  by_contra! hq
  have hi := leakage (hh s hs hu q hq) E (ε := 0) le_rfl (fun f hf => (he f hf).le) g
  exact hg.not_ge (by simpa using hi)

end Coherent.Entropy

end QGCT.Masking
