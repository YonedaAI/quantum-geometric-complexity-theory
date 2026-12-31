module

public import QGCT.Gap.WitnessPrice
public import QGCT.Gap.Ladder

/-!
# Extending the fractional dual over one ladder step

The old boundary retains d units of capacity. Charge d to A and B, and
e to C. The total gate budget is d+e. The new boundary X has load 2d,
leaving e−d available for the next step.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n k b c d e : ℕ} {F : Family n} {D : Pair n} {w : Triple n → ℕ}

def Reserved (F : Family n) (D : Pair n) (b c : ℕ) (w : Triple n → ℕ) : Prop :=
  ∀ P, pairLoad F w P + (if P = D then c else 0) ≤ b

theorem Reserved.capacity (h : Reserved F D b c w) : Capacity F b w :=
  fun P => le_trans (Nat.le_add_right _ _) (h P)

namespace Gadget

variable (g : Gadget n)

def appendWeights (F : Family n) (w : Triple n → ℕ) (d e : ℕ) (T : Triple n) :=
  if T ∈ F then w T else if T = g.C then e else d

theorem append_sum (hf : g.Fresh F) (w : Triple n → ℕ) (d e : ℕ) (f : Triple n → ℕ → ℕ) :
    (∑ T ∈ g.attach F, f T (g.appendWeights F w d e T)) =
      f g.A d + (f g.B d + (f g.C e + ∑ T ∈ F, f T (w T))) := by
  have ha : g.A ∉ F := fun h => (hf _ h).1 (by simp [A,triangle])
  have hb : g.B ∉ F := fun h => (hf _ h).1 (by simp [B,triangle])
  have hc : g.C ∉ F := fun h => (hf _ h).1 (by simp [C,triangle])
  have hs : (∑ T ∈ F, f T (g.appendWeights F w d e T)) = ∑ T ∈ F, f T (w T) :=
    sum_congr rfl fun T ht => by simp [appendWeights,ht]
  rw [attach,sum_insert (by simp [ha,g.A_ne_B,g.A_ne_C]),
    sum_insert (by simp [hb,g.B_ne_C]),sum_insert hc,hs]
  simp [appendWeights,ha,hb,hc,g.A_ne_C,g.B_ne_C]

theorem append_weight (hf : g.Fresh F) (w : Triple n → ℕ) (d e : ℕ) :
    (∑ T ∈ g.attach F, g.appendWeights F w d e T) =
      d + (d + (e + ∑ T ∈ F, w T)) :=
  g.append_sum hf w d e (fun _ q => q)

theorem append_load (hf : g.Fresh F) (w : Triple n → ℕ) (d e : ℕ) (P : Pair n) :
    pairLoad (g.attach F) (g.appendWeights F w d e) P =
      (if Hit g.A P then d else 0) + ((if Hit g.B P then d else 0) +
      ((if Hit g.C P then e else 0) + pairLoad F w P)) :=
  g.append_sum hf w d e (fun T q => if Hit T P then q else 0)

theorem load_new (hf : g.Fresh F) (w : Triple n → ℕ) (P : Pair n) (hp : ¬g.Old P) :
    pairLoad F w P = 0 := by
  apply sum_eq_zero
  intro T ht
  have hu : ¬Hit T P := fun h => hp ⟨fun he => (hf _ ht).1 (h he),
    fun he => (hf _ ht).2 (h he)⟩
  simp [hu]

theorem reserve_step (hf : g.Fresh F) (hw : Reserved F g.start b d w)
    (he : d+e=b) (hc : 2*d+c=b) :
    Reserved (g.attach F) g.X b c (g.appendWeights F w d e) := by
  intro P
  rw [g.append_load hf]
  by_cases ho : g.Old P
  · have hx : P ≠ g.X := fun h => g.not_old_X (h ▸ ho)
    have hy : P ≠ g.Y := fun h => g.not_old_Y (h ▸ ho)
    have hb : ¬Hit g.B P := fun hh => g.hit_B hh ho
    have hh : ¬Hit g.C P := fun hh => g.hit_C hh ho
    rw [ite_eq_right hb,ite_eq_right hh,ite_eq_right hx]
    have hu := hw P
    by_cases ha : Hit g.A P
    · have hs := ((g.hit_A ha).resolve_left hx).resolve_left hy
      rw [ite_eq_left hs] at hu
      rw [ite_eq_left ha]
      omega
    rw [ite_eq_right ha]
    omega
  rw [g.load_new hf w P ho]
  by_cases hx : P = g.X
  · subst P
    rw [ite_eq_left g.X_A,ite_eq_left g.X_B,ite_eq_right g.X_not_C,ite_eq_left rfl]
    omega
  rw [ite_eq_right hx]
  by_cases ha : Hit g.A P
  · have hy : P = g.Y := ((g.hit_A ha).resolve_left hx).resolve_right
      (fun h => ho (h.symm ▸ g.old_start))
    subst P
    rw [ite_eq_left ha,ite_eq_right g.Y_not_B,ite_eq_left g.Y_C]
    omega
  rw [ite_eq_right ha]
  split_ifs <;> omega

end Gadget

end QGCT.Gap.Cover
