module

public import QGCT.Masking.LayerStructural
public import QGCT.Masking.LayerCounting

/-!
# The top degree of the sparse addressing example

The two labels contributing to any one data bit are a difference
of a point mass and hence lose one degree. The exceptional label is
a single point on the address cube, retaining the entire degree.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Noise Rigidity

variable {n d r : ℕ} {f : BooleanFunction n}

theorem Noise.Low.field (h : Low r f) : FieldLow r (fun x => bit (f x)) := by
  induction r generalizing f with
  | zero => intro x; simp [h x]
  | succ r ih =>
    intro v
    have hh : increment (fun x => bit (f x)) v = fun x => bit (diff f v x) := by
      funext x
      simp only [increment,diff,combine,translates]
      cases f x <;> cases f (shift v x) <;> decide
    rw [hh]
    exact ih (h v)

namespace Layers

theorem all_low (f : BooleanFunction n) : Low (n+1) f := by
  have he (w) : (2:ℤ)^(0+1) ∣ coeff f w - coeff (emptyTable n) w := coeff_two _ _ w
  have hh : combine f (emptyTable n) = f := by funext; simp [combine,emptyTable]
  rw [← hh]
  exact transform_low he (by omega : n < 0+(n+1))

def point (a : BitString n) : BooleanFunction n := fun x => decide (x = a)

theorem point_not_low (a : BitString n) : ¬ Low n (point a) := by
  intro h
  have hu : ∀ x, point a x = false := by
    cases n with
    | zero => exact h
    | succ n =>
      apply h.zero_of_light
      have he : Noise.weight (point a) = 1 := by
        have hs : univ.filter (fun x => point a x = true) = {a} := by ext; simp [point]
        rw [Noise.weight,hs,card_singleton]
      rw [he,mul_one]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
  simpa [point] using hu a

variable (tag : Option (Fin d) ↪ BitString r)

theorem vector_low (i : Fin d) : Low r (fun y => vector tag y i) := by
  let v := shift (tag none) (tag (some i))
  have he (y : BitString r) : shift v y = tag none ↔ y = tag (some i) := by
    have hh : shift v (tag none) = tag (some i) := by
      unfold v
      rw [shift_comm _ (tag none),shift_twice]
    exact ⟨fun h => by rw [← hh,← h,shift_twice],fun h => by rw [h,← hh,shift_twice]⟩
  have hh : (fun y => vector tag y i) = diff (point (tag none)) v := by
    funext y
    simp only [vector,diff,combine,point,translates,he]
    by_cases h : y = tag none
    · simp [h]
    simp [h]
  rw [hh]
  exact all_low _ v

theorem sign_sum_bit {I : Type*} (S : Finset I) (p : I → ZMod 2) :
    zs (bit.symm (∑ i ∈ S, p i)) = ∏ i ∈ S, zs (bit.symm (p i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => rw [sum_insert hi,prod_insert hi,bit_add,zs_xor,ih]

theorem readBit_sum (y : BitString r) (z : BitString d) :
    bit (readBit tag y z) = ∑ i, bit (z i) * bit (vector tag y i) := by
  apply bit.symm.injective
  apply zs_injective
  rw [Equiv.symm_apply_apply,readBit_sign,chi,sign_sum_bit]
  simp [bit_mul,Bool.and_comm]

theorem address_low : Low (r+1) (address tag id) := by
  apply FieldLow.boolean
  simp only [address,readBit_sum,id]
  apply FieldLow.sum _ (fun i x => bit (front d r x i) * bit (vector tag (back d r x) i))
  exact fun i _ => (low_back (vector_low tag i).field d).mul_linear
    (l := fun x => bit (front d r x i)) (fun _ _ => bit_xor _ _)

theorem address_part :
    combine (exceptional tag id) (address tag id) = point (tag none) ∘ back d r := by
  funext x
  cases hh : address tag id x <;> simp [combine,exceptional,hh,point]

theorem pair_low : Low (r+1) (exceptional tag id) :=
  (address_low tag).add ((all_low (point (tag none))).pullback (back d r) (fun _ _ => rfl))

theorem not_low_part : ¬ Low r (combine (exceptional tag id) (address tag id)) := by
  rw [address_part]
  intro h
  have he := h.pullback (fun y => Fin.append (origin d) y) (by
    intro v x
    funext i
    cases i using Fin.addCases <;> simp [shift,origin])
  exact point_not_low (tag none) (by simpa [Function.comp_def] using he)

theorem unpad (p : ℕ) (h : Low r (pad p f)) : Low r f := by
  have he := h.pullback (fun x => Fin.append x (origin p)) (by
    intro v x
    funext i
    cases i using Fin.addCases <;> simp [shift,origin])
  simpa [pad,Function.comp_def] using he

theorem sparse_pair (hd : d < 2^r) (hn : d+r ≤ n) :
    ∃ f g : BooleanFunction n, Low (r+1) f ∧ Low (r+1) g ∧ SampleAgreement f g d ∧
      ¬ Low r (combine f g) := by
  have hc : Fintype.card (Option (Fin d)) ≤ Fintype.card (BitString r) := by
    simpa [BitString] using (show d+1 ≤ 2^r from hd)
  obtain ⟨tag⟩ := Function.Embedding.nonempty_of_card_le hc
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le hn
  exact ⟨_,_,(pair_low tag).pad p,(address_low tag).pad p,(address_match tag id).pad p,
    fun h => not_low_part tag (unpad p h)⟩

end Layers

end QGCT.Masking
