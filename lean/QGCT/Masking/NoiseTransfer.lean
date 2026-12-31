module

public import QGCT.Masking.NoiseBranch
public import QGCT.Masking.ConditionedDerivative
public import QGCT.Masking.Joint

/-!
# Exact circuit transfer with noisy translated samples

A sample means an arbitrary fixed set of input positions and the
joint law of the output bits under a single uniform translation.
Total variation is normalized. A tolerance of r/(2·2^n) costs at most
r+1 positions. The recovered Boolean function is exact.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Voting Rigidity

namespace Noise

variable {n d m k r B : ℕ} {f g : BooleanFunction n}

/-- Total variation distance between the translated output laws on S.
Padding outside S by false is common to the two laws. -/
def tv (f g : BooleanFunction n) (S : Finset (BitString n)) : ℝ :=
  (variation (translates f) (translates g) S : ℝ) / (2 * 2^n)

def TVClose (f g : BooleanFunction n) (d : ℕ) (ε : ℝ) : Prop :=
  ∀ S, #S ≤ d → tv f g S ≤ ε

theorem tvClose_iff : TVClose f g d ((r : ℝ)/(2*2^n)) ↔
    Bounded (translates f) (translates g) d r := by
  simp only [TVClose,tv,Bounded,div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < 2*2^n)]
  norm_cast

theorem Aligned.entries {A C : Finset (BitString n)}
    (h : Aligned (translates f) (translates g) A C m) :
    Conditioned.Equal f g A C m := by
  intro xs
  let Y := univ.image xs
  have hy : #Y ≤ m := card_image_le.trans (by simp)
  have he := h Y hy (fun u => ∏ i, zs (u (xs i)))
  have hm (i) : xs i ∈ Y := mem_image_of_mem _ (mem_univ i)
  have hh := congrArg (fun z : ℤ => (z : ℝ)) he
  simpa only [sample,clip_apply _ (hm _),translates,Int.cast_sum,Int.cast_prod,zs_cast,
    Conditioned.entry] using hh

theorem shift_entry (f : BooleanFunction n) (A : Finset (BitString n))
    (a : BitString n) (xs : Fin m → BitString n) :
    Conditioned.entry f (A.image (shift a)) xs =
      Conditioned.entry f A (fun i => shift a (xs i)) := by
  have he (u x : BitString n) : shift (shift a u) x = shift u (shift a x) := by
    funext
    simp [shift,Bool.xor_comm,Bool.xor_left_comm]
  have hi : Function.Injective (shift a) := (translate a).injective
  rw [Conditioned.entry,Conditioned.entry,sum_image hi.injOn]
  simp only [he]

theorem Aligned.condition {A C : Finset (BitString n)}
    (he : Aligned (translates f) (translates g) A C m) (hA : A.Nonempty) (hC : C.Nonempty) :
    ∃ S T : Finset (BitString n), Conditioned.Equal f g S T m ∧
      (fun _ => false) ∈ S ∧ T.Nonempty := by
  obtain ⟨a,ha⟩ := hA
  refine ⟨A.image (shift a),C.image (shift a),fun xs => ?_,?_,hC.image _⟩
  · rw [shift_entry,shift_entry,he.entries]
  exact mem_image.mpr ⟨a,ha,shift_self a⟩

theorem TVClose.condition (h : TVClose f g d ((r : ℝ)/(2*2^n))) (hr : r < 2 * 2^n)
    (hc : r + 1 + m ≤ d) :
    ∃ A C : Finset (BitString n), Conditioned.Equal f g A C m ∧
      (fun _ => false) ∈ A ∧ C.Nonempty := by
  obtain ⟨A,C,hA,hC,he⟩ := (tvClose_iff.mp h).branch (by simpa [BitString] using hr) hc
  exact he.condition hA hC

theorem TVClose.transfer (h : TVClose f g d ((r : ℝ)/(2*2^n))) (hr : r < 2 * 2^n)
    (hc : r + 1 + 2*k ≤ d) (hk : 0 < k) (hb : 0 < B) (hB : 2^n ≤ B^(2*k)) :
    size f ≤ reconstruction n B (size g) ∧
      batchSize f ≤ reconstruction n B (batchSize g) := by
  obtain ⟨A,C,he,ha,ht⟩ := h.condition hr hc
  have hh : #C ≤ B^(2*k) := (card_le_univ C).trans (by simpa [BitString] using hB)
  exact ⟨he.size_le ha ht hb hk hh,Nat.ceil_le.mpr (he.price_le ha ht hb hk hh (Nat.le_ceil _))⟩

end Noise

end QGCT.Masking
