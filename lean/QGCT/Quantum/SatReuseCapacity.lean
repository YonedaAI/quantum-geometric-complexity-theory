module

public import QGCT.Quantum.SatReuseEigen

/-!
# Even the aggregate of disjoint pair graphs respects capacity
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatReuse

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor QGCT.Quantum.SatCorrelation
open QGCT.Quantum.Unbranched
open scoped Classical BigOperators

variable {n k m : ℕ} {C : Circuit signature n 1}

variable (h : 3*m ≤ k)

def channel (z : BitString m) := scaleBy (graph h) (packet h z)

lemma channel_pos (z : BitString m) (x y) : 0 ≤ channel h z x y := by
  refine mul_nonneg ((answers h).positive _ _) (mul_nonneg ?_ ?_) <;>
    simp [packet] <;> split <;> norm_num

lemma channel_symm (z : BitString m) (x y) : channel h z x y = channel h z y x := by
  rw [channel,scaleBy,scaleBy,(answers h).symmetric x y,mul_comm (packet h z x)]

theorem channel_disjoint {z z' : BitString m} (hz : z ≠ z') (x y y') :
    channel h z x y * channel h z' x y' = 0 := by
  unfold channel scaleBy
  have hu := packet_disjoint h hz x
  rcases mul_eq_zero.mp hu with h|h <;> rw [h] <;> ring

lemma channel_row (z : BitString m) (x y) (hz : channel h z x y ≠ 0) :
    tag h x = z ∧ tag h y = z ∧ channel h z x y = graph h x y := by
  have hx : tag h x = z := by
    by_contra he
    simp [channel,scaleBy,packet,he] at hz
  have hy : tag h y = z := by
    by_contra he
    simp [channel,scaleBy,packet,he] at hz
  exact ⟨hx,hy,by simp [channel,scaleBy,packet,hx,hy]⟩

lemma channel_le (z : BitString m) (x y) : channel h z x y ≤ graph h x y := by
  by_cases hw : channel h z x y = 0
  · exact hw.trans_le ((answers h).positive x y)
  exact (channel_row h z x y hw).2.2.le

lemma incidence_bound {V : BitString (k+1) → BitString (k+1) → ℝ}
    (hv : ∀ x y, V x y ≤ graph h x y) (x i) : addressIncidence (V x) x id i ≤ 1 := by
  refine le_trans ?_ ((answers h).limit x i)
  exact sum_le_sum fun y _ => by split <;> first | exact hv x y | exact le_rfl

theorem channel_residual (z : BitString m) (j : Fin m) :
    Residual (channel h z) (tag h) (fun x => checks h x j) := by
  have hw (x y) (hy : channel h z x y ≠ 0) : graph h x y ≠ 0 := left_ne_zero_of_mul hy
  exact ⟨⟨channel_pos h z,channel_symm h z,incidence_bound h (channel_le h z)⟩,
    fun x y hy => (answers h).same _ _ (hw x y hy),
    fun x y hy => (separates h j).opposite _ _ (hw x y hy)⟩

theorem aggregate {J : Type} [Fintype J] (u : J ↪ BitString m) :
    Capacity (fun x y => ∑ j, channel h (u j) x y) := by
  refine ⟨fun x y => sum_nonneg fun j _ => channel_pos h _ x y,
    fun x y => sum_congr rfl fun j _ => channel_symm h _ _ _,incidence_bound h ?_⟩
  intro x y
  by_cases hx : ∃ j, tag h x = u j
  · obtain ⟨j,hj⟩ := hx
    rw [sum_eq_single j]
    · exact channel_le _ _ _ _
    · intro i _ hij
      exact by_contra fun hn =>
        hij (u.injective ((channel_row h _ x y hn).1.symm.trans hj))
    simp
  have hz : ∀ j, channel h (u j) x y = 0 := fun j =>
    by_contra fun hn => hx ⟨j,(channel_row h _ _ _ hn).1⟩
  simpa only [hz,sum_const_zero] using (answers h).positive x y


end QGCT.Quantum.SatReuse
