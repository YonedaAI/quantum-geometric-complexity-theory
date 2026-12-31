module

public import QGCT.TensorPricing.GraphPriceTests

/-!
# The universal binary test including the zero rank

Changing any singleton auxiliary alphabet to two symbols shifts all
positive-rank readings by one bit while leaving rank zero at zero.
A single test also covers the exceptional rank range {0,1}.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset
open scoped Kronecker

namespace QGCT.TensorPricing

namespace Context

variable {r s q d : ℕ}

def fullMenu (d : ℕ) := if d = 1 then {2} else (menu d).image (max 2)

theorem full_bound (h : q ∈ fullMenu d) : 2 ≤ q ∧ q ≤ 2*d := by
  unfold fullMenu at h
  split at h
  · rw [mem_singleton] at h
    omega
  obtain ⟨r,hr,rfl⟩ := mem_image.mp h
  have hh := menu_bound hr
  omega

theorem boost_jump (hr : 0 < r) (h : bits r q < bits (r+1) q) :
    bits r (max 2 q) < bits (r+1) (max 2 q) := by
  rcases le_or_gt 2 q with hq|hq
  · rwa [max_eq_right hq]
  have hp := jump_pos h
  have he (s : ℕ) (hs : 0 < s) : bits s (max 2 q) = bits s q + 1 := by
    rw [← bits_scaled hs hp]
    unfold bits
    have : q = 1 := by omega
    simp [this,mul_comm]
  rw [he _ hr,he _ (Nat.succ_pos _)]
  exact Nat.succ_lt_succ h

theorem full_separates (d : ℕ) : Separates d (fullMenu d) := by
  intro r hr hu
  obtain ⟨q,hq,hh⟩ := menu_separates d r hr hu
  exact ⟨max 2 q,by rw [fullMenu,ite_eq_right (by omega)]; exact mem_image_of_mem _ hq,
    boost_jump hr hh⟩

theorem full_card (hd : 0 < d) : #(fullMenu d) = max 1 (d/2) := by
  by_cases h : d = 1
  · simp [fullMenu,h]
  rw [max_eq_right (by omega)]
  refine le_antisymm ?_ (full_separates d).minimum
  rw [fullMenu,ite_eq_right h]
  exact card_image_le.trans_eq (menu_card d)

theorem full_test (hs : s ≤ d) :
    r < s ↔ ∃ q ∈ fullMenu d, bits r q < bits s q := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos r with rfl|hr
    · have hd := h.trans_le hs
      obtain ⟨q,hq⟩ := card_pos.mp ((show 0 < max 1 (d/2) by omega).trans_eq
        (full_card hd).symm)
      have hu : 1 < s*q := (full_bound hq).1.trans (Nat.le_mul_of_pos_left q h)
      refine ⟨q,hq,?_⟩
      simp only [bits,zero_mul,Nat.clog_zero_right]
      exact Nat.clog_pos (by decide) hu
    obtain ⟨q,hq,hh⟩ := full_separates d r hr (h.trans_le hs)
    exact ⟨q,hq,hh.trans_le (bits_mono h q)⟩
  rintro ⟨q,_,h⟩
  exact lt_of_not_ge fun hs => h.not_ge (bits_mono hs q)

variable {P K X Y U V I : Type*} [PseudoMetricSpace P] [Field K]
  [Fintype X] [Fintype Y] [Fintype U] [Fintype V] {a b : P}

theorem full_rank_iff (hab : 0 < dist a b) {M : Matrix X Y K} {N : Matrix U V K}
    (hd : N.rank ≤ d) :
    M.rank < N.rank ↔ ∃ q ∈ fullMenu d, reading a b M q + dist a b ≤ reading a b N q := by
  simp only [reading_step hab]
  exact full_test hd

theorem full_necessary [Fintype I] {R C : I → Type*} [∀ i, Fintype (R i)] [∀ i, Fintype (C i)]
    (hd : 0 < d) (A : ∀ i, Matrix (R i) (C i) K)
    (h : ∀ r, r < d → ∃ i, cost a b (1 : Matrix (Fin r) (Fin r) K) (A i) ≠
      cost a b (1 : Matrix (Fin (r+1)) (Fin (r+1)) K) (A i)) :
    max 1 (d/2) ≤ Fintype.card I := by
  obtain ⟨i,_⟩ := h 0 hd
  exact max_le (Fintype.card_pos_iff.mpr ⟨i⟩) (necessary A (fun r _ => h r))

end Context

end QGCT.TensorPricing
