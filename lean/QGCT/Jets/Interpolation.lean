module

public import QGCT.Jets.Peel
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Interpolation on the moment curve
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology Classical

namespace QGCT.Jets

open Polynomial

def applyTo (q : ℝ[X]) (v : ℕ → ℝ) := q.sum fun n a => a * v n

@[simp] theorem apply_zero (v : ℕ → ℝ) : applyTo 0 v = 0 := sum_zero_index _
@[simp] theorem apply_mono (v : ℕ → ℝ) (r : ℕ) (a : ℝ) :
    applyTo (monomial r a) v = a * v r := sum_monomial_index _ _ (zero_mul _)

theorem apply_plus (q r : ℝ[X]) (v : ℕ → ℝ) :
    applyTo (q+r) v = applyTo q v + applyTo r v :=
  sum_add_index _ _ _ (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

theorem word_poly (w : List ℕ) (f : List ℕ → ℝ) :
    ∃ q : ℝ[X], ∀ v, reduce (variation v w) f = applyTo q v := by
  induction w generalizing f with
  | nil => exact ⟨0,fun _ => by simp⟩
  | cons r w ih =>
    obtain ⟨q,hq⟩ := ih (fun l => f (r::l))
    refine ⟨monomial r (f w) + q,fun v => ?_⟩
    rw [variation_cons,reduce_cons,reduce_pref,hq,apply_plus,apply_mono,mul_comm (v r)]

theorem linear_poly (P : Expr) (f : List ℕ → ℝ) :
    ∃ q : ℝ[X], ∀ v, reduce (derive v P) f = applyTo q v := by
  induction P with
  | nil => exact ⟨0,fun _ => by simp [derive]⟩
  | cons e P ih =>
    rcases e with ⟨c,w⟩
    obtain ⟨q,hq⟩ := word_poly w (fun l => c * f l)
    obtain ⟨r,hr⟩ := ih
    refine ⟨q+r,fun v => ?_⟩
    rw [derive,reduce_append,reduce_scaled,← reduce_mul,hq,hr,apply_plus]

/-- Every finite block of directions spans on every tail. -/
def Rich (u : ℕ → ℕ → ℝ) :=
  ∀ q : ℝ[X], (∀ᶠ k in atTop, applyTo q (u k) = 0) → q = 0

theorem ordinary_rich {g : ℕ → ℝ} (hg : Function.Injective g) : Rich (ordinary g) := by
  intro q he
  obtain ⟨m,hm⟩ := eventually_atTop.mp he
  have hi : Function.Injective (fun n : ℕ => g (n+m)) :=
    fun _ _ h => Nat.add_right_cancel (hg h)
  apply eq_zero_of_infinite_isRoot
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨n,rfl⟩
  rw [Set.mem_ofPred_eq,IsRoot,eval_eq_sum]
  exact hm _ (Nat.le_add_left _ _)

theorem Rich.interpolate {u : ℕ → ℕ → ℝ} (hu : Rich u)
    (P : Expr) (f : List ℕ → ℝ)
    (he : ∀ᶠ k in atTop, reduce (derive (u k) P) f = 0) :
    ∀ v, reduce (derive v P) f = 0 := by
  obtain ⟨q,hq⟩ := linear_poly P f
  have hz : q = 0 := hu q (he.mono fun k hk => (hq (u k)).symm.trans hk)
  exact fun v => by rw [hq,hz,apply_zero]

theorem rigidity {p g : ℕ → ℝ} (A : Axis) (h : Law p g) (hp : ∀ k, 0 < p k)
    (hr : Rich (A.direction g))
    {P : Expr} {d : ℕ} (hd : pureDeg d P)
    (he : ∀ t, A.ok d t → weightAt p g A P t = 0) (v : ℕ → ℝ) :
    value P v = 0 := by
  induction d generalizing P with
  | zero =>
    rw [← he 0 (A.base)]
    apply reduce_congr
    intro e hh
    rw [List.length_eq_zero_iff.mp (hd _ hh)]
    simp [atom,spike]
  | succ d ih =>
    have hz : value (derive v P) v = 0 := by
      apply ih (derive_degree v hd)
      intro t ht
      apply hr.interpolate P (fun w => atom p g A w t) _ v
      filter_upwards [A.extend ht] with k hk
      have hw := he _ hk.1
      rw [h.peel_poly hd hk.2] at hw
      exact (mul_eq_zero.mp hw).resolve_left (hp k).ne'
    rw [euler v hd] at hz
    exact (mul_eq_zero.mp hz).resolve_left (by positivity)

end QGCT.Jets
