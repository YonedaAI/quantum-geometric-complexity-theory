module

public import QGCT.Cycles.SatCloudCorrection

/-!
# The leading constant for terminal odd order

With r equal to the bit length of the cloud cap, the least number of
initial raw bits one must allow fixed is asymptotic to 8 r log₂ r.
The unrestricted converse changes at most one SAT bit per prefix.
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

variable {M L a c : ℕ}

def ForcesEnd (n M L : ℕ) := ∀ f : Word → Bool, Cap f n M → OddEnd f n (n-L)

theorem terminal_lower (h : ForcesEnd n M L) (hn : L+46 ≤ n) (a : ℕ) :
    M.size ≤ limit L a := by
  refine Nat.size_le.mpr (lt_of_not_ge ?_)
  intro hM
  have he := h _ (by
    simpa [Nat.add_sub_of_le (by omega : L ≤ n)] using
      corrected_cap (show 46 ≤ n-L by omega) a L hM)
  exact corrected_even (show 46 ≤ n-L by omega) L a
    (by simpa [Nat.add_sub_of_le (by omega : L ≤ n)] using he)

theorem terminal_ineq (h : ForcesEnd n M L) (hn : L+46 ≤ n) (a : ℕ) :
    8*M.size*(a+1) ≤ L+34+8*2^a*(a+1) := by
  have he := terminal_lower h hn a
  unfold limit ceiling at he
  have hh := Nat.mul_le_mul_right (8*(a+1)) he
  rw [add_mul] at hh
  nlinarith only [hh,Nat.div_mul_le_self (L+34) (8*(a+1))]

theorem bit_cost (hr : r.size.size+1 ≤ r.size) :
    2^(r.size-r.size.size-1)*(r.size-r.size.size-1+1) ≤ r := by
  let a := r.size-r.size.size-1
  calc
    _ ≤ 2^a*2^r.size.size := Nat.mul_le_mul_left _
      (le_trans (show r.size-r.size.size-1+1 ≤ r.size by omega)
        (Nat.size_le.mp le_rfl).le)
    _ = 2^(r.size-1) := by rw [← pow_add];unfold a;congr 1;omega
    _ ≤ r := Nat.lt_size.mp (by omega)

theorem terminal_needed (h : ForcesEnd n M L) (hn : L+46 ≤ n)
    (hs : r = M.size) (hr : 1 ≤ r) (hk : r.size.size+1 ≤ r.size) :
    8*r*r.size ≤ L + 8*r*(r.size.size+6) := by
  have he := terminal_ineq h hn (r.size-r.size.size-1)
  rw [← hs] at he
  have ha : r.size-r.size.size-1+1+r.size.size = r.size := by omega
  nlinarith only [he,bit_cost hk,hr,congrArg (fun x => 8*r*x) ha]

theorem terminal_sufficient (hr : 1 ≤ r) : overhead r ≤ 8*r*r.size+8*r*20 := by
  unfold overhead margin extent
  nlinarith only [hr,Nat.size_le_self r]

theorem terminal_bounds (hs : r = M.size) (hr : 1 ≤ r) (hk : r.size.size+1 ≤ r.size)
    (hn : overhead r + 46 ≤ n) :
    ∃ L, ForcesEnd n M L ∧ (∀ K, ForcesEnd n M K → L ≤ K) ∧
      8*r*r.size ≤ L + 8*r*(r.size.size+6) ∧ L ≤ overhead r := by
  have he : ForcesEnd n M (overhead r) := fun _ hf =>
    available_odd hf hr (by omega) (by rw [hs]; exact Nat.size_le.mp le_rfl)
  have hh : ∃ L, ForcesEnd n M L := ⟨_,he⟩
  have hl := Nat.find_min' hh he
  exact ⟨Nat.find hh,Nat.find_spec hh,fun _ h => Nat.find_min' hh h,
    terminal_needed (Nat.find_spec hh) (by omega) hs hr hk,hl⟩

theorem terminal_minimax (hs : r = M.size) (hr : 1 ≤ r)
    (hc : (c+1)*(r.size.size+20) ≤ r.size) (hn : overhead r+46 ≤ n) :
    ∃ L, ForcesEnd n M L ∧ (∀ K, ForcesEnd n M K → L ≤ K) ∧
      c*(8*r*r.size) ≤ (c+1)*L ∧ c*L ≤ (c+1)*(8*r*r.size) := by
  have hk : r.size.size+1 ≤ r.size := by
    rw [add_mul,one_mul] at hc
    omega
  obtain ⟨L,hL,hmin,hl,hu⟩ := terminal_bounds hs hr hk hn
  refine ⟨L,hL,hmin,?_,?_⟩
  · have he : (c+1)*(r.size.size+6) ≤ r.size :=
      (Nat.mul_le_mul_left _ (by omega : r.size.size+6 ≤ r.size.size+20)).trans hc
    nlinarith only [Nat.mul_le_mul_left (c+1) hl, Nat.mul_le_mul_left (8*r) he]
  have he : c*20 ≤ r.size := (Nat.mul_le_mul (by omega : c ≤ c+1)
    (by omega : 20 ≤ r.size.size+20)).trans hc
  nlinarith only [Nat.mul_le_mul_left c (hu.trans (terminal_sufficient hr)),
    Nat.mul_le_mul_left (8*r) he]


end Census

end Suffix

end CloudGeometry

end QGCT.Cycles
