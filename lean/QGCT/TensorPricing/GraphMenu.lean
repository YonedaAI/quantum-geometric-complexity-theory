module

public import QGCT.TensorPricing.GraphContext

/-!
# Exact number of auxiliary dimensions for universal rank tests

For ranks from 1 through d, exactly floor(d/2) contextual binary
network prices suffice. Each auxiliary dimension can expose only
one consecutive jump in the upper half. Conversely, doubling both
ranks translates the two prices by the same bit, so the upper half
controls all smaller comparisons.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset
open scoped Kronecker

namespace QGCT.TensorPricing

namespace Context

variable {r s q d : ℕ} {Q : Finset ℕ}

def upper (d : ℕ) := Ico (d-d/2) d

def menu (d : ℕ) := (upper d).image calibration

def Separates (d : ℕ) (Q : Finset ℕ) :=
  ∀ r : ℕ, 0 < r → r < d → ∃ q ∈ Q, bits r q < bits (r+1) q

theorem jump_pos (h : bits r q < bits (r+1) q) : 0 < q := by
  by_contra! hq
  simp [bits,Nat.eq_zero_of_le_zero hq] at h

theorem upper_iff : r ∈ upper d ↔ 2*r ≥ d ∧ r < d := by
  rw [upper,mem_Ico]
  omega

theorem upper_card (d : ℕ) : #(upper d) = d/2 := by
  rw [upper,Nat.card_Ico]
  omega

theorem unique_jump (hr : r ∈ upper d) (hs : s ∈ upper d)
    (hra : bits r q < bits (r+1) q) (hsa : bits s q < bits (s+1) q) : r = s := by
  rw [upper_iff] at hr hs
  have hq := jump_pos hra
  have ha := bits_scaled (r := r) (by omega) hq
  have hb := bits_scaled (r := s) (by omega) hq
  rcases lt_trichotomy r s with h|h|h
  · have h₁ := bits_mono (show r+1 ≤ s from h) q
    have h₂ := bits_mono (show s+1 ≤ 2*r by omega) q
    omega
  · exact h
  have h₁ := bits_mono (show s+1 ≤ r from h) q
  have h₂ := bits_mono (show r+1 ≤ 2*s by omega) q
  omega

theorem Separates.minimum (h : Separates d Q) : d/2 ≤ #Q := by
  have he (r : upper d) : ∃ q ∈ Q, bits r.val q < bits (r.val+1) q := by
    have hr := upper_iff.mp r.property
    exact h r.val (by omega) hr.2
  choose q hq hq' using he
  have hi : Function.Injective (fun r : upper d => (⟨q r,hq r⟩ : Q)) := by
    intro r s hrs
    have e : q r = q s := congrArg Subtype.val hrs
    exact Subtype.ext (unique_jump r.property s.property (hq' r) (e.symm ▸ hq' s))
  simpa only [Fintype.card_coe,upper_card] using Fintype.card_le_of_injective _ hi

theorem menu_separates (d : ℕ) : Separates d (menu d) := by
  suffices ∀ k r : ℕ, d-r ≤ k → 0 < r → r < d →
      ∃ q ∈ menu d, bits r q < bits (r+1) q from
    fun r hr hu => this (d-r) r le_rfl hr hu
  intro k
  induction k with
  | zero => intro r hr hp hu; omega
  | succ k ih =>
    intro r hr hp hu
    by_cases ha : d ≤ 2*r
    · exact ⟨_,mem_image_of_mem _ (upper_iff.mpr ⟨ha,hu⟩),cutoff hp (Nat.lt_succ_self r)⟩
    obtain ⟨q,hq,hh⟩ := ih (2*r) (by omega) (by omega) (by omega)
    have hp' := jump_pos hh
    have he := hh.trans_le (bits_mono (show 2*r+1 ≤ 2*(r+1) by omega) q)
    rw [bits_scaled hp hp',bits_scaled (Nat.succ_pos _) hp'] at he
    exact ⟨q,hq,Nat.lt_of_succ_lt_succ he⟩

theorem menu_card (d : ℕ) : #(menu d) = d/2 :=
  le_antisymm (card_image_le.trans_eq (upper_card d)) (menu_separates d).minimum

theorem menu_bound (h : q ∈ menu d) : 0 < q ∧ q < 2*d := by
  obtain ⟨r,hr,rfl⟩ := mem_image.mp h
  have hu := upper_iff.mp hr
  have hh := calibration_bounds (r := r) (by omega)
  omega

theorem rank_test (hr : 0 < r) (hd : s ≤ d) :
    r < s ↔ ∃ q ∈ menu d, bits r q < bits s q := by
  constructor
  · intro h
    obtain ⟨q,hq,hh⟩ := menu_separates d r hr (h.trans_le hd)
    exact ⟨q,hq,hh.trans_le (bits_mono h q)⟩
  rintro ⟨q,_,h⟩
  exact lt_of_not_ge fun hs => h.not_ge (bits_mono hs q)

end Context

end QGCT.TensorPricing
