module

public import QGCT.Lacunary.Series

/-!
# Every positive recorded level supplies infinitely many chords
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset Filter Topology
open scoped Classical
open QGCT.Spectral QGCT.Comparison

open Cslib Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open Cslib.Complexity.Ladner Cslib.Complexity.RecursiveCore
open QGCT.Uniform

open QGCT.Torsion
namespace QGCT.Lacunary

variable (s : Bool) (i : ℕ)

theorem small_index (j : ℕ) : stream s i j ≤ j := by
  have h := Control.quadratic (le_refl (stream s i j))
  nlinarith [Nat.le_mul_self (stream s i j)]

theorem silent (M : ℕ) : stream s i (2*M+1) = 0 := by
  by_contra! hn
  have hl : 0 < level s i (word (2*M+1)) := Nat.pos_of_ne_zero hn
  obtain ⟨_,hu,he,_⟩ := Control.reality hl
  have hx := ((legal_iff _ _ _ _ _).mp hu).1.2.1
  have hh := hl.trans_le (he.le.trans hx)
  have hi := index_word (2*M+1)
  cases hw : word (2*M+1) with
  | nil => simp [hw,left] at hh
  | cons b v =>
    cases b with
    | false => simp [hw,left] at hh
    | true =>
      have heq : 2*M+1 = 2*(v.foldr Nat.bit 1) := by
        simpa [hw,index,Nat.bit_true] using hi.symm
      omega

variable {i} {A : Set Word}

theorem recurrent (hi : Decides i A) {d : ℕ} (hd : d ∈ band s i) (hp : 0 < d) :
    ∃ᶠ j in atTop, stream s i j = d := by
  obtain ⟨x,hx,y,hy,hc⟩ := hi.witness hp hd
  apply frequently_atTop.mpr
  intro n
  obtain ⟨t,ht,hk⟩ := (((escape x y d).eventually (eventually_ge_atTop n)).and
    (hi.repeats hx hy hc)).exists
  exact ⟨index (encode x y d t),ht,by rw [stream,word_index,hk]⟩

abbrev Active (s : Bool) (i : ℕ) := {d : ℕ // d+1 ∈ band s i}

theorem active_sums (hi : Decides i A) (M : ℕ) :
    AlgebraicIndependent ℚ (fun d : Active s i => response M (stream s i) (d.val+1)) :=
  independent M (d := fun d : Active s i => d.val+1)
    (fun _ _ he => Subtype.ext (Nat.succ.inj he)) (small_index s i)
    (fun d => recurrent s hi d.property (by omega))

end QGCT.Lacunary
