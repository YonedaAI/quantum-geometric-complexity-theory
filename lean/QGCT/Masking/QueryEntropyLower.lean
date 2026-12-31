module

public import QGCT.Masking.QueryEntropySynthesis

/-!
# Uniform lower order for coherent tests of high circuit complexity

The logarithmic denominator is the remaining address length. This works even for exponential budgets within
the class counting range. The lower bound holds on every nonempty
subproperty and simultaneously for every larger comparison class.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter
open scoped Classical

namespace Coherent.Entropy

open Interpolation (bits bits_scale)
open Witness

variable {n s q : ℕ} {F : Finset (BooleanFunction n)}

theorem small_faces (hn : 16 ≤ n) (hs : 6*n ≤ s) (ht : s ≤ n^6)
    (hm : n^13 < 2^((n-1)/2)) (hq : 7168 * gap n s * q ≤ bits n s) :
    Faces (fun f => f ∈ Table.circuits n s) q := by
  have hu : bits n s ≤ n^13 := by
    apply (Nat.le_succ _).trans ((bits_scale hn (by omega : n+1 ≤ s)).2.trans _)
    apply (Nat.mul_le_mul (Nat.mul_le_mul hn ht) ((Nat.log_le_self ..).trans ht)).trans_eq
    ring
  have hl : Nat.log 2 (bits n s) ≤ (n-1)/2 :=
    (Nat.log_mono_right (hu.trans hm.le)).trans_eq (Nat.log_pow (by decide) _)
  have hg : n/2 ≤ gap n s := by unfold gap; omega
  apply Table.circuits_faces hn hs
  have hg' : 0 < gap n s := by omega
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 7168 * gap n s)
  apply hq.trans
  apply (Nat.le_add_left _ (circuitBits n s)).trans
  apply (Table.exponent_bound hn hs ht).trans
  exact (Nat.mul_le_mul_right _ hg).trans_eq (by ring)

theorem uniform_faces : ∃ C : ℕ, 0 < C ∧ ∀ᶠ n in atTop, ∀ s : ℕ,
    6*n ≤ s → bits n s ≤ 2^n → ∀ q, C * gap n s * q ≤ bits n s →
    Faces (fun f => f ∈ Table.circuits n s) q := by
  obtain ⟨A,hA⟩ := Interpolation.dense
  obtain ⟨r,hr⟩ := power_room A
  refine ⟨7168+4*2^r,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 16,eventually_ge_atTop (2^(r+1)),
    Noise.block_growth 1 13] with n hn hw hm
  intro s hs hu q hq
  rcases le_total s (n^6) with ht|ht
  · apply small_faces hn hs ht hm
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right ..))).trans hq
  exact large_faces hA hn ht hu hr hw
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_left ..))).trans hq)

theorem saturated (h : Faces (fun f => f ∈ Table.circuits n s) q)
    (hF : Table.circuits n s ⊆ F) : (matrix F q).rank = #(masks n q) := by
  apply blocked_full
  rintro x ⟨E,hx,hE⟩
  have hh := E.face_bound h (ε := 0) le_rfl (fun f hf => (hE f (own_cloud (hF hf))).le) x
  exact hx.not_ge (by simpa using hh)

theorem leakage (h : Faces (fun f => f ∈ Table.circuits n s) q)
    (E : Experiment n q) {ε : ℝ} (he : 0 ≤ ε)
    (hE : ∀ f, size f ≤ s → E.accept f ≤ ε) (g : BooleanFunction n) :
    E.accept g ≤ (2 * 2^n + 1 : ℝ)^(2*q) * ε :=
  E.face_bound h he (fun f hf => hE f ((Table.in_circuits _).mp hf)) g

end Coherent.Entropy

end QGCT.Masking
