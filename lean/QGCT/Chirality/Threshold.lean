module

public import QGCT.Chirality.Meter

/-!
# Within a factor of twelve of the minimum consecutive sampling time
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate InnerProductSpace
open Module Finset
open QGCT.Rotor QGCT.Resolution

open QGCT.Uniform QGCT.Uniform.Level QGCT.Comparison
open Cslib Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open Cslib.Complexity.Ladner Cslib.Complexity.RecursiveCore
open QGCT.Spectral QGCT.Interferometer QGCT.Tomography

namespace QGCT.Chirality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

open QGCT.Frobenius

variable (s : Bool) (i n d : ℕ)

def Fails (K : ℕ) := ¬ Consistent n (2*d+1) (recordBits s i n K)

theorem full_span : Fails s i n d (period d) ↔ Control.Crosses s i d n := by
  have hd : (2*d+1)/2 = d := by omega
  rw [Fails,digital_iff (by rw [hd]),Control.Crosses,Control.calibrated,Blocks.meets_iff]
  omega

theorem persistent {K L : ℕ} (h : Fails s i n d K) (hL : K ≤ L) : Fails s i n d L := by
  rintro ⟨B,y,hb⟩
  exact h ⟨B,y,fun j => hb ⟨j.val,by omega⟩⟩

theorem onset :
    Control.Crosses s i d n ↔
      ∃ K, d+1 ≤ K ∧ K ≤ 12*(d+1) ∧ IsLeast {l | Fails s i n d l} K := by
  constructor
  · intro hc
    have hh := (full_span s i n d).mpr hc
    have he : ∃ l, Fails s i n d l := ⟨_,hh⟩
    have hl := Nat.find_spec he
    exact ⟨Nat.find he,by
        by_contra! hn
        exact hl (short (by omega)),
      (Nat.find_min' he hh).trans (period_le _),hl,fun _ hk => Nat.find_min' he hk⟩
  rintro ⟨K,_,_,hk⟩
  have ht : Fails s i n d (K + period d) :=
    persistent s i n d hk.1 (by omega)
  have hd : (2*d+1)/2 = d := by omega
  rw [Fails,digital_iff (by rw [hd]; omega)] at ht
  rw [Control.Crosses,Control.calibrated,Blocks.meets_iff]
  omega

theorem every_time (K : ℕ) (hk : period d ≤ K) :
    Fails s i n d K ↔ Exceeds s i d n := by
  have hd : (2*d+1)/2 = d := by omega
  rw [Fails,digital_iff (by rwa [hd]),Exceeds,memory]

def Certifies := ∀ l, ∃ m, Fails s i m l (period l)

theorem digital_binary :
    ∃ (C : Cycle) (j : ℕ), Decides j C.verifier.language ∧
      (P encBits ≠ NP encBits ↔ Certifies false j) ∧
      (Certifies false j ↔ Unbounded false j) ∧
      (∀ n d, Fails false j n d (period d) ↔
        Detects (board false j (2*n+1) d (ZMod 2) 2)) := by
  obtain ⟨C,j,hj,hp,_,_⟩ := binary
  have he : Certifies false j ↔ Unbounded false j := by
    rw [equivalent]
    exact forall_congr' fun _ => exists_congr fun _ => full_span _ _ _ _
  refine ⟨C,j,hj,hp.trans he.symm,he,fun m l => ?_⟩
  rw [full_span,Control.Crosses,Control.calibrated,exact_board]

end QGCT.Chirality
