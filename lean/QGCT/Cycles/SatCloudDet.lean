module

public import QGCT.Cycles.SatCloudSquare

/-!
# Paired phase determinants on a raw sign square

If the positive corner is the unique point with its label, the
integer phase matrix has determinant −2. Every other determinant
forces a shared label with one of three negative corners.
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

namespace Control

namespace Square

def sign (v : Bool) : ℤ := if v then -1 else 1

def phase (A : Bool → Bool → Bool) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![sign (A false false),sign (A false true);
     sign (A true false),sign (A true true)]

theorem delta (A : Bool → Bool → Bool) :
    (phase A).det = sign (A false false) * sign (A true true) -
      sign (A false true) * sign (A true false) := by
  rw [Matrix.det_fin_two]
  rfl

theorem det_single {A : Bool → Bool → Bool} {c : Bool}
    (ha : A false false ≠ c) (hb : A false true = c)
    (hc : A true false = c) (hd : A true true = c) : (phase A).det = -2 := by
  rw [delta,hb,hc,hd,Bool.eq_not_of_ne ha]
  cases c <;> decide

theorem det_const {A : Bool → Bool → Bool} {c : Bool}
    (h : ∀ u v, A u v = c) : (phase A).det = 0 := by simp [delta,h]

theorem det_separate {A : Bool → Bool → Bool} (L R : Bool → Bool)
    (h : ∀ u v, A u v = xor (L u) (R v)) : (phase A).det = 0 := by
  have hs (x y : Bool) : sign (xor x y) = sign x * sign y := by cases x <;> cases y <;> decide
  simp only [delta,h,hs]
  ring

def flipAt (i : Fin 3) : Bool × Bool := ![(true,false),(false,true),(true,true)] i

theorem flip_nonzero (i : Fin 3) : flipAt i ≠ (false,false) := by
  fin_cases i <;> decide

theorem det_failure {A : Bool → Bool → Bool} (h : (phase A).det ≠ -2) :
    ∃ i : Fin 3, A false false = A (flipAt i).1 (flipAt i).2 := by
  by_contra! he
  apply h
  exact det_single (c := !A false false) (by simp) (Bool.eq_not_of_ne (he 1).symm)
    (Bool.eq_not_of_ne (he 0).symm) (Bool.eq_not_of_ne (he 2).symm)

def readout (f : Word → Bool) (b n : ℕ) (j : Fin q) (z : BitString r) (x : Word)
    (u v : Bool) := f (box b n j z x u v)

def defects (f : Word → Bool) (b n r : ℕ) (j : Fin q) (x : Word) :=
  univ.filter fun z : BitString r => (phase (readout f b n j z x)).det ≠ -2

def shared (f : Word → Bool) (b n r : ℕ) (j : Fin q) (x : Word) (a : Fin 3 × Bool) :=
  univ.filter fun z : BitString r =>
    readout f b n j z x false false = a.2 ∧
    readout f b n j z x (flipAt a.1).1 (flipAt a.1).2 = a.2

theorem defect_cover (f : Word → Bool) (b n r : ℕ) (j : Fin q) (x : Word) :
    defects f b n r j x ⊆ univ.biUnion (shared f b n r j x) := by
  intro z hz
  obtain ⟨i,hi⟩ := det_failure ((mem_filter.mp hz).2)
  exact mem_biUnion.mpr ⟨(i,readout f b n j z x false false),mem_univ _,
    mem_filter.mpr ⟨mem_univ _,rfl,hi.symm⟩⟩

theorem defect_large {M : ℕ} {j : Fin q} {x : Word}
    (h : 6*M < (defects f b n r j x).card) :
    ∃ a, M < (shared f b n r j x a).card := by
  by_contra! he
  apply h.not_ge
  refine ((card_le_card (defect_cover ..)).trans card_biUnion_le).trans ?_
  simpa using (sum_le_sum (s := univ) (fun i _ => he i))

end Square

end Control

end Suffix

end CloudGeometry

end QGCT.Cycles
