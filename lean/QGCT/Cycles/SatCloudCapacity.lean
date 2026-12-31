module

public import QGCT.Cycles.SatCloudUpper

/-!
# The threshold for arbitrary disjoint prefix families

We realize 2^r choices with a common prefix length asymptotic to rm.
A converse gives the same leading constant, even when the positive
suffixes need to be preserved at only one length.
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

def large (c : ℕ) :=
  max (max (38*c) 235) (max (11*(c+1)*(c+2)) (2*(c+2)*overhead (3*(c+1))))

theorem compare {c L : ℕ} (hm : large c ≤ m) (hr : 1 ≤ r)
    (h : r*((c+1)*m) ≤ (c+2)*(L+11)) : c*(r*m) ≤ (c+1)*L := by
  have hm' : 11*(c+1)*(c+2) ≤ m := by unfold large at hm;omega
  have he := hm'.trans (Nat.le_mul_of_pos_left _ hr : m ≤ r*m)
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < c+2)
  nlinarith only [Nat.mul_le_mul_left (c+1) h,he]

theorem Packing.necessary_size [Fintype I] {P : I → Word} (h : Packing P n m)
    {c : ℕ} (hm : large c ≤ m) (hr : 1 ≤ r) (hs : 2^r ≤ Fintype.card I) :
    c*(r*m) ≤ (c+1)*(n-m) := by
  apply compare hm hr
  exact h.lower_length (Nat.succ_pos c) (by
    change 2*(c+2)*overhead (3*(c+1)) ≤ m
    unfold large at hm
    omega) hs

theorem margin_le {c : ℕ} (hm : large c ≤ m) (hr : 18*c ≤ r) :
    c * margin (m/8) r ≤ (c+1)*(r*m) := by
  have h₁ : 38*c ≤ m := by unfold large at hm;omega
  have h₂ : 224 ≤ m := by unfold large at hm;omega
  have h₃ : 8*(m/8) ≤ m := Nat.mul_div_le ..
  unfold margin
  nlinarith only [Nat.mul_le_mul_left r h₁,Nat.mul_le_mul_left c h₂,
    Nat.mul_le_mul_left m hr,Nat.mul_le_mul_left c h₃,Nat.mul_le_mul_left (c*r) h₃]

theorem Family.necessary_size (F : Family (BitString r) n m)
    {c : ℕ} (hm : large c ≤ m) (hr : 1 ≤ r) :
    c*(r*m) ≤ (c+1)*(n-m) :=
  (F.packing (by unfold large at hm;omega)).necessary_size hm hr (by simp [BitString])

def Realized (m r L : ℕ) := Nonempty (Family (BitString r) (m+L) m)

theorem sharp_capacity {c : ℕ} (hc : 0 < c) (hm : large c ≤ m)
    (hr : 18*c ≤ r) (hs : r ≤ 2^(m/8)) :
    ∃ L, Realized m r L ∧ (∀ K, Realized m r K → L ≤ K) ∧
      c*(r*m) ≤ (c+1)*L ∧ c*L ≤ (c+1)*(r*m) := by
  have he : Realized m r (margin (m/8) r) := ⟨prefixFamily le_rfl hs le_rfl⟩
  have hh : ∃ L, Realized m r L := ⟨_,he⟩
  refine ⟨Nat.find hh,Nat.find_spec hh,fun _ h => Nat.find_min' hh h,?_,
    (Nat.mul_le_mul_left _ (Nat.find_min' hh he)).trans (margin_le hm hr)⟩
  obtain ⟨F⟩ := Nat.find_spec hh
  simpa using F.necessary_size hm (by omega)

end Suffix

end CloudGeometry

end QGCT.Cycles
