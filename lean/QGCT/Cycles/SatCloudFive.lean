module

public import QGCT.Cycles.SatCloudGuard

/-!
# Five independent controls on eight raw address bits

Four outer tags can stop the clause independently. The fifth
control stops the inner address and sets the sign to false. In
both cases the first literal is absent or negative on a short name.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace CloudGeometry

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity

variable {n d p q k r : ℕ} {f : Word → Bool}


namespace Suffix
open QGCT.Deletion (formula parse clause lit semantics)
variable {I : Type} {b m t : ℕ}

namespace Census

namespace Marginal
variable {x y P : Word} {a s j L M : ℕ} {c : Bool}

def segment (p q r s t b : Bool) : Word := [p,true,q,t,r,true,s,t && b]

def pin (w : Word) (z : Bool) := delimit (delimit (delimit w ++ [z]))

def release (u : BitString d) : ℕ → Word → Word → Bool → Word
  | _, [], w, z => pin w z
  | j, b::v, w, z =>
    segment (switches u j) (switches u (j+1)) (switches u (j+2)) (switches u (j+3))
      (switches u (j+4)) b ++ release u (j+5) v w z

def valid (u : BitString d) (j m : ℕ) :=
  ∀ i, j ≤ i → i < j+m → switches u i = true

theorem segment_layout (k j : ℕ) (b : Bool) :
    Layout (fun u : BitString (k+1) => segment (switches u j) (switches u (j+1))
      (switches u (j+2)) (switches u (j+3)) (switches u (j+4)) b) := by
  have hs (p : ℕ) : Layout (fun u : BitString (k+1) => [switches u p]) := by
    obtain ⟨a,h⟩ := switches_layout (k := k) p
    exact fun i => ⟨a,fun u v he => congrArg (fun t => [t][i]?) (h u v he)⟩
  have ht : Layout (fun u : BitString (k+1) => [switches u (j+4) && b]) := by
    obtain ⟨a,h⟩ := switches_layout (k := k) (j+4)
    exact fun i => ⟨a,fun u v he => congrArg (fun t => [t && b][i]?) (h u v he)⟩
  have one {F G : BitString (k+1) → Word} (hF : Layout F) (hG : Layout G)
      (h : ∀ u, (F u).length = 1) := append_layout hF hG h
  exact one (hs j) (one (constant_layout [true] k) (one (hs (j+1)) (one (hs (j+4))
    (one (hs (j+2)) (one (constant_layout [true] k) (one (hs (j+3)) ht (fun _ => rfl))
    (fun _ => rfl)) (fun _ => rfl)) (fun _ => rfl)) (fun _ => rfl)) (fun _ => rfl))
    (fun _ => rfl)

theorem release_layout (k j : ℕ) (v w : Word) (z : Bool) :
    Layout (fun u : BitString (k+1) => release u j v w z) := by
  induction v generalizing j with
  | nil => exact constant_layout _ _
  | cons b v ih => exact append_layout (segment_layout k j b) (ih (j+5)) (n := 8) (fun _ => rfl)

theorem pin_cons (b : Bool) (v : Word) (z : Bool) :
    pin (b::v) z = segment true true true true true b ++ pin v z := rfl

theorem release_ok (u : BitString d) (j : ℕ) (v w : Word) (z : Bool)
    (h : valid u j (5*v.length)) : release u j v w z = pin (v++w) z := by
  induction v generalizing j with
  | nil => rfl
  | cons b v ih =>
    unfold valid at h
    rw [List.length_cons] at h
    rw [release,h j le_rfl (by omega),h (j+1) (by omega) (by omega),
      h (j+2) (by omega) (by omega),h (j+3) (by omega) (by omega),
      h (j+4) (by omega) (by omega),ih (j+5) (fun i hi hi' => h i (by omega) (by omega)),
      List.cons_append,pin_cons]

theorem release_length (u : BitString d) (j : ℕ) (v w : Word) (z : Bool) :
    (release u j v w z).length = (pin (v++w) z).length := by
  induction v generalizing j with
  | nil => rfl
  | cons b v ih =>
    rw [release,List.length_append,ih,List.cons_append,pin_cons,List.length_append]
    rfl

theorem release_nonempty (u : BitString d) (j : ℕ) (v w y : Word) (z : Bool) :
    release u j v w z ++ y ≠ [] := by
  have he : 0 < (release u j v w z ++ y).length := by
    rw [List.length_append,release_length]
    simp only [pin,length_delimit]
    omega
  exact List.ne_nil_of_length_pos he


end Marginal

end Census

end Suffix

end CloudGeometry

end QGCT.Cycles
