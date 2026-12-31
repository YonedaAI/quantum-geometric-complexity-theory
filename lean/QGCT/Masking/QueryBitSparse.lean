module

public import QGCT.Masking.QueryBitScale

/-!
# Single sparse separating targets at every polynomial budget

Use counting only to start the finite game. Afterwards keep the
labels on the chosen list and reset every other entry to zero. The
same list certifies the resulting sparse target over the entire cheap
class. The target itself has an explicit polynomial gate upper bound.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Voting QGCT.Batch Noise Filter Cslib.Circuits
open scoped Classical

namespace Coherent.Binary

open Amplifier

variable {n m B t s : ℕ} {u f : BooleanFunction n}
  {z : Fin m → BitString n} {H : BooleanFunction n → Prop} {E : Experiment n t}

theorem Joint.relabel (h : Joint B f z H E) (hm : 0 < m) (hB : 0 < B)
    (ha : ∀ i, u (z i) = f (z i)) : Joint B u z H E := by
  have hb : Bounded B u z := by
    intro w
    simpa only [Amplifier.multiplier,ha] using h.bounded w
  have he (g) : E.accept g = Amplifier.value B t u z g := by
    rw [h.formula]
    simp only [Amplifier.value,Moments.response,correlation,ha]
  have hd : labelled u z = labelled f z := by
    unfold labelled
    congr 1
    exact funext ha
  refine ⟨hb,h.ready,he,⟨h.certificate.1,?_,h.certificate.2.2⟩,fun g hg => hd.symm ▸ h.below g hg⟩
  rw [he,Amplifier.value,← mul_div_assoc,le_div_iff₀ (by positivity)]
  have hu := mul_le_mul_of_nonneg_left (response_self (k := t) u z)
    (by positivity : (0:ℝ) ≤ 2^n * (B:ℝ)^2)
  linarith only [hu]

theorem Joint.sparse (h : Joint B f z H E) (hm : 0 < m) (hB : 0 < B) :
    ∃ u : BooleanFunction n, (∀ x ∉ univ.image z, u x = false) ∧
      size u ≤ m*(2*n+2) + 6 ∧ Joint B u z H E := by
  let u := fun x => if x ∈ univ.image z then f x else false
  have he : edits u (emptyTable n) ≤ m := by
    apply le_trans _ (show #(univ.image z) ≤ m from card_image_le.trans (by simp))
    apply card_le_card
    intro x hx
    by_contra hn
    exact (mem_filter.mp hx).2 (by simp only [u,ite_eq_right hn,emptyTable])
  have hc : size (emptyTable n) ≤ 1 := (Synthesis.const (s := inputs n) false).complexity_le
  refine ⟨u,fun x hx => by simp only [u,ite_eq_right hx],?_,h.relabel hm hB ?_⟩
  · exact (edits_cost u (emptyTable n)).trans (by linarith only [hc,Nat.mul_le_mul_right (2*n+2) he])
  exact fun i => ite_eq_left (mem_image_of_mem _ (mem_univ i))

def length (n s : ℕ) := tests n (n+2) (classExponent n s)

theorem length_positive (n s : ℕ) : 0 < length n s := by
  unfold length tests Game.samples
  positivity

theorem sparse_at (B : ℕ) (hB : 0 < B) (hr : Resolves n B (halfOrder n))
    (hs : 6*(n+1) ≤ s)
    (hn : classExponent n (reconstruction n B s) < 2^n) :
    ∃ (u : BooleanFunction n) (z : Fin (tests n B (classExponent n s)) → BitString n) (E : Experiment n (halfOrder n)),
      (∀ x ∉ univ.image z, u x = false) ∧ size u ≤ tests n B (classExponent n s) * (2*n+2) + 6 ∧
      (s:ℝ) < maximumPrice {u} ∧ Joint B u z (Cheap s) E := by
  let r := reconstruction n B s
  have hl : 2^0 * #(Table.prices n r) < 2^(2^n) := by
    rw [pow_zero,one_mul]
    exact (Table.prices_card ..).trans_lt (Nat.pow_lt_pow_right (by decide) hn)
  obtain ⟨f,hf⟩ := outside_exists hl
  have hu : r < batchSize f := Nat.lt_ceil.mpr (lt_of_not_ge (mt (Table.in_prices f).mpr hf))
  obtain ⟨z,E,hE⟩ := joint_price hB hr hs hu
  obtain ⟨u,hz,hs',h⟩ := hE.sparse (by unfold tests Game.samples; positivity) hB
  exact ⟨u,z,E,hz,hs',lt_of_not_ge (fun he => labelled_high u z (h.below u he)),h⟩

/-- A polynomial list produces a sparse separating target. -/
theorem sparse_exists (hs : 6*(n+1) ≤ s)
    (hn : classExponent n (reconstruction n (n+2) s) < 2^n) :
    ∃ (u : BooleanFunction n) (z : Fin (length n s) → BitString n) (E : Experiment n (halfOrder n)),
      (∀ x ∉ univ.image z, u x = false) ∧ size u ≤ length n s * (2*n+2) + 6 ∧
      (s:ℝ) < maximumPrice {u} ∧ Joint (n+2) u z (Cheap s) E :=
  sparse_at (n+2) (Nat.succ_pos _) (resolves n) hs hn

/-- Both certificate obstructions hold for the same list separating
one sparse target from every predicate below the price budget. -/
theorem polynomial_sparse {s : ℕ → ℕ} (hs : PolynomiallyBounded s)
    (hl : ∀ᶠ n in atTop, 6*(n+1) ≤ s n) {k : ℕ} (hk : 0 < k) :
    PolynomiallyBounded (fun n => length n (s n) * (2*n+2) + 6) ∧
    ∀ᶠ n in atTop, ∃ (u : BooleanFunction n) (z : Fin (length n (s n)) → BitString n)
      (E : Experiment n (halfOrder n)),
      (∀ x ∉ univ.image z, u x = false) ∧ size u ≤ length n (s n) * (2*n+2) + 6 ∧
      (s n:ℝ) < maximumPrice {u} ∧ Joint (n+2) u z (Cheap (s n)) E ∧
      CostlyLow (labelled u z) (halfOrder n) k := by
  have hm : PolynomiallyBounded (fun n => length n (s n)) := batch_test_length hs
  have hc := costly_low hm (Eventually.of_forall fun _ => length_positive ..) hk
  obtain ⟨d,hd⟩ := classExponent_poly (reconstruction_poly (B := fun n => n+2) hs (by fun_prop))
  refine ⟨by fun_prop,?_⟩
  filter_upwards [hc,hl,hd,power_domination d] with n hn hs' hb ht
  obtain ⟨u,z,E,hz,hu,hp,hE⟩ := sparse_exists hs' (hb.trans_lt ht)
  exact ⟨u,z,E,hz,hu,hp,hE,hn u z⟩

end Coherent.Binary

end QGCT.Masking
