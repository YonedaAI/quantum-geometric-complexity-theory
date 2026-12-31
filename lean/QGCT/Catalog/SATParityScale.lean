module

public import QGCT.Catalog.SATParityPanel

/-!
# An inner-product panel at every sufficiently large input length

Choose 2s address-data variables with s equal to input length divided
by 512 times its binary width plus a constant in that width. The
middle segment occupies at least half the word.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open _root_.Turing Finset

variable {k h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {R : Finset (Name d)}

namespace Parity

open Matrix

def factor (m : ℕ) := 512*(m.size+4)
def size (m : ℕ) := m / factor m

theorem fill {a : ℕ} (ha : 190 ≤ a) : ∃ p q, gapLength p q = a := by
  let q := (7*a)%11
  refine ⟨(a-19*q)/11,q,?_⟩
  unfold gapLength q
  omega

theorem padding (hc : 2*cost d ≤ m) (hm : 380 ≤ m) :
    ∃ p q, length d p q = m ∧ m ≤ 2*gapLength p q := by
  obtain ⟨p,q,he⟩ := fill (show 190 ≤ m-cost d by omega)
  exact ⟨p,q,by unfold length; omega,by omega⟩

theorem word_bound (hd : 1 ≤ d) (hu : d ≤ m) :
    cost d ≤ d * (128*(m.size+4)) := by
  have hx : raw d ≤ m.size+3 := by
    unfold raw width
    apply Nat.succ_le_succ
    rw [Nat.size_le,pow_add]
    have he : m < 2^m.size := Nat.size_le.mp le_rfl
    omega
  have hk : 0 < m.size := Nat.size_pos.mpr (by omega)
  have he : 2*unitSize d ≤ d*(2*unitSize d) := Nat.le_mul_of_pos_left _ hd
  calc
    _ ≤ d*(2*unitSize d) + d*linkSize d + d*unitSize d :=
      by unfold cost; omega
    _ = d*(3*unitSize d+linkSize d) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by unfold unitSize linkSize; omega)

theorem size_bounds (hm : 8*factor m ≤ m) :
    8 ≤ size m ∧ size m*factor m ≤ m ∧ m < 2*size m*factor m := by
  have hp : 0 < factor m := by unfold factor; omega
  have hl : 8 ≤ size m := (Nat.le_div_iff_mul_le hp).mpr hm
  have hu : m < (size m+1)*factor m := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  exact ⟨hl,Nat.div_mul_le_self _ _,hu.trans_le (Nat.mul_le_mul_right _ (by omega))⟩

theorem every_length (hm : 8*factor m ≤ m) :
    ∃ p q, length (2*size m) p q = m ∧ m ≤ 2*gapLength p q := by
  obtain ⟨hl,hu,_⟩ := size_bounds hm
  have hb : 2*size m ≤ m := (Nat.mul_comm _ _).le.trans
    ((Nat.mul_le_mul_left _ (show 2 ≤ factor m by unfold factor; omega)).trans hu)
  apply padding _ (by unfold factor at hm; omega)
  calc
    _ ≤ 2*((2*size m)*(128*(m.size+4))) := Nat.mul_le_mul_left _ (word_bound (by omega) hb)
    _ = size m*factor m := by unfold factor; ring
    _ ≤ _ := hu

end Parity

end QGCT.Catalog.Split
