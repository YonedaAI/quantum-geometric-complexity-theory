module

public import QGCT.Cycles.SatCloudMatched

/-!
# An unconditional lower bound for local threshold labels

A polynomial query bound forces the sign degree on the raw n-bit
input slice to be at least twice the panel scale minus a logarithmic
term, even when the local observations vary arbitrarily with n.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace CloudGeometry

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity

variable {n d p q k r : ℕ} {f : Word → Bool}

open Filter

theorem raw_power (a d n : ℕ) : a * (n+1)^d < 2^(a+n.size*d) := by
  have hn : n+1 ≤ 2^n.size := Nat.size_le.mp le_rfl
  rw [pow_add,pow_mul]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn d)).trans_lt
    (Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity))

theorem adequate (a d : ℕ) :
    ∀ᶠ n : ℕ in atTop, a + n.size*d + 8 ≤ size n := by
  have hp : PolynomiallyBounded (fun s : ℕ => (a+s*d+8)*(512*(s+4))*2) := by fun_prop
  obtain ⟨u,hu⟩ := eventually_atTop.mp hp.eventually_lt_two_pow
  filter_upwards [eventually_ge_atTop (2^u)] with n hn
  have hs := Nat.lt_size.mpr hn
  have ht := hu n.size hs.le
  have hm : 2^n.size ≤ n*2 := by
    have hl : 2^(n.size-1) ≤ n := Nat.lt_size.mp (by omega)
    calc
      _ = 2^((n.size-1)+1) := by rw [show n.size-1+1=n.size by omega]
      _ ≤ _ := by rw [pow_succ]; exact Nat.mul_le_mul_right _ hl
  apply (Nat.le_div_iff_mul_le (show 0 < factor n by unfold factor;omega)).mpr
  exact Nat.le_of_mul_le_mul_right (ht.le.trans hm) (by decide : 0 < 2)

theorem eligible {a d : ℕ} (h : a+n.size*d+8 ≤ size n) : 8*factor n ≤ n := by
  exact (Nat.mul_le_mul_right _ (show 8 ≤ size n by omega)).trans (Nat.div_mul_le_self ..)

theorem Threshold.large (h : Threshold f n k) (hk : k ≤ size n) {a d : ℕ}
    (ht : a+n.size*d+8 ≤ size n) :
    ∃ r > a*(n+1)^d, Nonempty (Matched f n r) := by
  refine ⟨_,?_,h.at_size (eligible ht) (by omega)⟩
  exact (raw_power ..).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem matched_eventually (f : Word → Bool) (a d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ k ≤ size n, Threshold f n k →
      ∃ r > a*(n+1)^d, Nonempty (Matched f n r) := by
  filter_upwards [adequate a d] with n hn
  exact fun _ hk h => h.large hk hn

theorem assisted_degree (ha : Assisted f d) (hn : 8*factor n ≤ n) (h : Threshold f n k) :
    2*size n ≤ k+7+n.size*(d*2) := by
  by_cases hk : k+2 ≤ 2*size n
  · obtain ⟨M⟩ := h.at_size hn hk
    have hb := (M.cloud (by positivity)).bound ha
    have he : 36 * (n+1)^(d*2) < 2^(6+n.size*(d*2)) := by
      rw [pow_add,pow_mul 2 n.size]
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (show n+1 ≤ 2^n.size from Nat.size_le.mp le_rfl) (d*2))).trans_lt
        (Nat.mul_lt_mul_of_pos_right (by decide : 36 < (2:ℕ)^6) (by positivity))
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hb.trans_lt he)
    omega
  omega

theorem no_assistance (h : ∃ᶠ n : ℕ in atTop, ∃ k ≤ size n, Threshold f n k)
    (d : ℕ) : ¬ Assisted f d := by
  intro ha
  obtain ⟨n,⟨k,hk,ht⟩,hn⟩ := (h.and_eventually (adequate 0 (d*2))).exists
  have := assisted_degree ha (eligible hn) ht
  omega

theorem clouds (h : ∃ᶠ n : ℕ in atTop, ∃ k ≤ size n, Threshold f n k) (a d N : ℕ) :
    ∃ n ≥ N, ∃ r > a*(n+1)^d, Nonempty (Cloud f n r) := by
  obtain ⟨n,⟨k,hk,ht⟩,hn,hs⟩ :=
    (h.and_eventually ((eventually_ge_atTop N).and (adequate a d))).exists
  obtain ⟨M⟩ := ht.at_size (eligible hs) (by omega)
  exact ⟨n,hn,_,(raw_power ..).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega)),⟨M.cloud (by positivity)⟩⟩

end CloudGeometry

end QGCT.Cycles
