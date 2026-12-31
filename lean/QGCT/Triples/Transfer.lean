module

public import QGCT.Triples.Pressure
public import QGCT.Triples.Minimal

/-!
# The same polynomial edit budget and obstruction scale on one family
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Triples

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Deletion QGCT.Consistency
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Consistency.Width
open QGCT.Cycles.CloudGeometry (Edge)
variable {d n k r : ℕ} {f : Word → Bool} {F : Set Word} {x y z : Word}

variable (K : Type*) [Field K] [Fintype K] (p : ℕ) [Fact p.Prime] [CharP K p]
variable {v : Langlands.Arithmetic.Place K} {D : Type*} [PseudoMetricSpace D]

def Robust (A : Test) (v : Langlands.Arithmetic.Place K) (u w : D)
    (f : Word → Bool) (φ : Formula) (b r : ℕ) :=
  ∃ S : Finset ℕ, 2^r + b ≤ S.card ∧ ∃ C : Slice A f φ S,
    ∀ E : Finset Word, E.card ≤ b → ∀ (answer : Bool → Bool) (g : Word → Bool),
    (∀ x, x.length = span φ → x ∉ E → g x = answer (f x)) →
    ∃ T : Finset ℕ, T.card = 2^r ∧ T ⊆ Slice.clean A φ S E ∧
      ∃ D : Slice A g φ T, D.pos = C.pos ∧ D.neg = C.neg ∧ D.color = answer C.color ∧
        Joint.Pressure K p v u w g (span φ) D.color r ∧
        (Calibrated {x | g x = true} → D.Faults E)

theorem robust_of_slice (hv : Odd (Langlands.Arithmetic.degree v)) (u w : D)
    {A : Test} {φ : Formula} {S : Finset ℕ} {b : ℕ} (h : φ.IsExactThreeDistinct)
    (hs : 2^r + b ≤ S.card) (C : Slice A f φ S) : Robust K p A v u w f φ b r :=
  ⟨S,hs,C,fun _ he _ _ hg => C.stable K p hv u w h hg (by omega)⟩

theorem transfer (A : Test) (hv : Odd (Langlands.Arithmetic.degree v)) (u w : D) :
    P encBits ≠ NP encBits ↔
      ∀ f, ComputableInPolyTime f encBits encBool → ∀ a d N : ℕ,
        ∃ φ : Formula, φ.IsExactThreeDistinct ∧ N ≤ size φ ∧
          ∃ r, a*(span φ+1)^d < 2^r ∧ Robust K p A v u w f φ (a*(span φ+1)^d) r := by
  constructor
  · intro hg f hf a d N
    obtain ⟨φ,h,hN,S,hs,⟨C⟩⟩ := abundant A hg hf a d N
    let b := a*(span φ + 1)^d
    let r := Nat.log 2 (b+1) + 1
    have hb : b+1 < 2^r := Nat.lt_pow_succ_log_self (by decide : 1<2) (b+1)
    have hu : 2^r ≤ (b+1)*2 := by
      rw [show r = Nat.log 2 (b+1) + 1 from rfl,pow_succ]
      exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 (by omega))
    change 4*(b+1) < S.card at hs
    exact ⟨φ,h,hN,r,Nat.lt_trans (Nat.lt_succ_self b) hb,
      robust_of_slice K p hv u w h (show 2^r+b ≤ S.card by omega) C⟩
  intro h
  apply obstruction (R:=Shift)
  intro f hf
  obtain ⟨_,_,_,r,_,S,hs,C,_⟩ := h f hf 0 0 0
  obtain ⟨i,hi⟩ := card_pos.mp ((lt_of_lt_of_le (by positivity) hs) : 0 < S.card)
  exact ⟨_,_,C.shift i,C.truth i,C.falsehood i,(C.on i hi).trans (C.off i hi).symm⟩
end QGCT.Triples
