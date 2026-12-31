module

public import QGCT.Locality.Loss
public import CslibFrontier.Computability.Circuit.Boolean.LinearHash

/-!
# One decreasing sequence of lookup tables handles many rows at once
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Locality

variable {n m k : ℕ}

open Cslib.BitString.LinearHash

def constants (n : ℕ) : Code n where
  words := Set.range fun a : Bool => fun _ => a
  zero := ⟨false,rfl⟩
  closed := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a ^^ b,rfl⟩

theorem constants_cheap (n : ℕ) : (constants n).Cheap 1 := by
  rintro _ ⟨a,rfl⟩
  exact (Synthesis.const (s := inputs n) a).complexity_le

theorem constants_full {R : Finset (BitString n)} (h : R.card ≤ 1) :
    (constants n).Full R := by
  intro f
  rcases R.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · exact ⟨_,(constants n).zero,by simp⟩
  exact ⟨fun _ => f x,⟨_,rfl⟩,fun y hy => congrArg f (card_le_one.mp h x hx y hy)⟩

def tables (m : ℕ) := univ.sup (size (n := m))

theorem table_size (f : BooleanFunction m) : size f ≤ tables m := le_sup (f := size) (mem_univ _)

def layerCost (n r t : ℕ) := bits r t * (4*n+1) + tables (bits r t)

def cost (n r : ℕ) : ℕ → ℕ
  | 0 => 1
  | t+1 => layerCost n r t + cost n r t + 4

theorem lookup_bound (r t : ℕ) (H : Fin (bits r t) → BitString n) :
    (Code.lookup (hash H)).Cheap (layerCost n r t) :=
  fun u hu => (Code.cheap_lookup _ table_size u hu).trans
    (Nat.add_le_add_right (complexity_linearHash_le H) _)

variable {I : Type*} (w : I → ℝ)

theorem layers (r t : ℕ) (hw : ∀ i, 0 ≤ w i)
    (J : Finset I) (R : I → Finset (BitString n)) (hR : ∀ i ∈ J, (R i).card ≤ 4^t) :
    ∃ (C : Code n) (T : Finset I), T ⊆ J ∧ C.Cheap (cost n r t) ∧
      (∀ i ∈ T, C.Full (R i)) ∧
      4*(2:ℝ)^r * (mass w J - mass w T) ≤ (2:ℝ)^t * mass w J := by
  induction t generalizing J R with
  | zero =>
    refine ⟨constants n,J,Subset.rfl,constants_cheap n,
      fun i hi => constants_full (by simpa using hR i hi),?_⟩
    simpa using mass_pos w J hw
  | succ t ih =>
    obtain ⟨H,T,ht,hr,he⟩ := shrink w J R r t hw hR
    obtain ⟨C,U,hu,hc,hf,hg⟩ := ih T (fun i => residue (hash H) (R i)) hr
    refine ⟨(Code.lookup (hash H)).add C,U,hu.trans ht,(lookup_bound r t H).add hc,
      fun i hi => restore (hf i hi),?_⟩
    rw [pow_succ (2:ℝ) t]
    have hh := mul_le_mul_of_nonneg_left (mass_mono w hw ht) (by positivity : 0 ≤ (2:ℝ)^t)
    linarith

end QGCT.Locality
