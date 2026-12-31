module

public import QGCT.Quantum.ParityVariation

/-!
# Many matched entries lie far apart in every row-major labeling
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Parity

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.Echo QGCT.Quantum.Token

variable {m a b k d h : ℕ} (g : Node (Fin a) (Fin b) ≃ Fin m)
    {σ : Perm (Fin b)} (hσ : σ.IsCycleOn Set.univ)

open scoped Classical

def gap (k : ℕ) (j : Fin a × Fin b) :=
  (g (.port j.2)).val+k < (g (.d j.1)).val ∨ (g (.d j.1)).val+k < (g (.port j.2)).val

lemma narrow_count (k : ℕ) (i : Fin a) :
    (univ.filter fun p : Fin b => ¬gap g k (i,p)).card ≤ 2*k+1 := by
  rw [← card_range (2*k+1)]
  apply card_le_card_of_injOn (fun p => (g (.port p)).val+k-(g (.d i)).val)
  · intro p hp
    have hn := (mem_filter.mp hp).2
    simp only [gap,not_or,not_lt] at hn
    exact mem_range.mpr (by dsimp only; omega)
  intro p hp q hq e
  dsimp only at e
  have h₁ := (mem_filter.mp hp).2
  have h₂ := (mem_filter.mp hq).2
  simp only [gap,not_or,not_lt] at h₁ h₂
  exact Node.port.inj (g.injective (Fin.ext (by omega)))

private lemma position {u v : Fin m} (x y : Fin m) (h : u.val+k < v.val) (hd : d ≤ m*k) :
    x.val+m*u.val+d ≤ y.val+m*v.val := by
  have := Nat.mul_le_mul_left m h
  rw [Nat.mul_succ,mul_add] at this
  omega

lemma wide_of_gap {j : Fin a × Fin b} (hj : gap g k j) (hd : d ≤ m*k) :
    Wide (paired g σ hσ) d j := by
  let T := paired g σ hσ
  have h₁ : (T.left j).val = (g (.c j.1)).val + m*(g (.port j.2)).val := rfl
  have h₂ : (T.right j).val = (g (.port (σ j.2))).val + m*(g (.d j.1)).val := rfl
  have h₃ : (early T j).val ≤ (T.left j).val := min_le_left _ _
  have h₄ : (early T j).val ≤ (T.right j).val := min_le_right _ _
  have h₅ : (T.left j).val ≤ (late T j).val := le_max_left _ _
  have h₆ : (T.right j).val ≤ (late T j).val := le_max_right _ _
  change (early T j).val+d ≤ (late T j).val
  rcases hj with h|h
  · have := position (g (.c j.1)) (g (.port (σ j.2))) h hd
    omega
  have := position (g (.port (σ j.2))) (g (.c j.1)) h hd
  omega

end QGCT.Quantum.Parity
