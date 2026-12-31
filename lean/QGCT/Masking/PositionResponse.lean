module

public import QGCT.Masking.PositionScale
public import QGCT.Moments.Experiment

/-!
# Failure of every supported moment probe, regardless of order

A probe is supported when one common translation places all its rows
inside one pool. Matching on the pool gives equal responses to every
such probe, including probes labelled by the hard target itself. The
conclusion also holds for the exact rank experiment.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Batch QGCT.Voting

namespace Positions

variable {n m k s : ℕ} {f g : BooleanFunction n} {D : Pool n} {F : Family n}

def Supported (F : Family n) (z : Fin m → BitString n) : Prop :=
  ∃ D ∈ F, ∃ a : BitString n, ∀ i, shift a (z i) ∈ D

theorem shift_cancel (a b x : BitString n) : shift (shift a b) (shift a x) = shift b x := by
  funext i
  simp [shift,Bool.xor_comm,Bool.xor_left_comm]

theorem Matches.transport (h : Matches F f g) {z : Fin m → BitString n} (hz : Supported F z) :
    ∃ e : Equiv.Perm (BitString n), Function.Involutive e ∧
      ∀ a i, f (shift a (z i)) = g (shift (e a) (z i)) := by
  obtain ⟨D,hd,u,hu⟩ := hz
  obtain ⟨e,hi,he⟩ := h D hd
  have ht : Function.Involutive (shift u) := by intro x; funext; simp [shift]
  let φ := fun a => shift u (e (shift u a))
  have hφ : Function.Involutive φ := by
    intro a
    unfold φ
    rw [ht,hi,ht]
  refine ⟨hφ.toPerm _,hφ,fun a i => ?_⟩
  have hh := he (shift u a) (shift u (z i)) (hu i)
  rw [shift_cancel] at hh
  change _ = g (shift (shift u (e (shift u a))) (z i))
  rw [hh,← shift_cancel u (e (shift u a)) (shift u (z i)),ht]

theorem Matches.response_eq (h : Matches F f g) (k : ℕ) {z : Fin m → BitString n}
    (hz : Supported F z) (u : BooleanFunction n) : response k u z f = response k u z g := by
  obtain ⟨e,_,he⟩ := h.transport hz
  apply Fintype.sum_equiv e
  intro a
  simp only [correlation,he]

theorem Matches.gain_eq (h : Matches F f g) (k : ℕ) {P : Probe n m} (hz : Supported F P.row) :
    P.gain f k = P.gain g k := by
  obtain ⟨e,_,he⟩ := h.transport hz
  rw [Probe.gain_expansion,Probe.gain_expansion]
  exact Fintype.sum_equiv e _ _ fun a => by simp only [he]

theorem Matches.level_eq (h : Matches F f g) (k : ℕ) {P : Probe n m} (hz : Supported F P.row) :
    P.level f k = P.level g k := by
  rw [Probe.level_eq,Probe.level_eq]
  congr 1
  have he := P.gain_identity f (k := k)
  rw [h.gain_eq k hz] at he
  exact Nat.cast_injective (R := ℝ) (by linarith only [he,P.gain_identity g (k := k)])

def SupportedTest (F : Family n) (k m : ℕ) (f : BooleanFunction n)
    (H : BooleanFunction n → Prop) : Prop :=
  ∃ z : Fin m → BitString n, Supported F z ∧
    ∀ g, H g → 2*response k f z g < response k f z f

theorem Matches.no_supported_test (h : Matches F f g) {H : BooleanFunction n → Prop} (hg : H g)
    (k m : ℕ) : ¬ SupportedTest F k m f H := by
  rintro ⟨z,hz,he⟩
  have hh := he g hg
  rw [← h.response_eq k hz] at hh
  linarith only [hh,response_nonneg (k := k) f z f]

theorem Matches.no_supported_tests (h : Matches F f g) (hg : size g ≤ s) (k m : ℕ) :
    ¬ SupportedTest F k m f (Small s) ∧ ¬ SupportedTest F k m f (Cheap s) :=
  ⟨h.no_supported_test hg k m,h.no_supported_test
    ((maximum_complexity g).trans (Nat.cast_le.mpr hg)) k m⟩

end Positions

end QGCT.Masking
