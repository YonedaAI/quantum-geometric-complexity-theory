module

public import QGCT.Cycles.SatCloudSpacer

/-!
# Sharp full-table cost also for a fixed number of bits

Tautological padding makes the additive overhead constant. For any
fixed positive cap M the overhead is asymptotic to size(M) times
the suffix depth, with the same estimate uniform in growing M.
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

def border (b r : ℕ) := r*(8*b+19)+24

def alignedFamily (hb : m/8 ≤ b) (hr : r ≤ 2^b) (hn : m + border b r ≤ n) :
    Family (BitString r) n m where
  pre z := insert n (rangeNames b r) z
  lengths z s hs := insert_length _ _ _ (by
    rw [range_length z hr];unfold border at hn;omega)
  correct z x hx := by
    rw [insert_truth,fresh_units (range_inj _ _)]
    intro i hi
    have ht := small_name ((Nat.div_le_div_right hx).trans hb) hi
    unfold rangeNames at ht
    omega
  disjoint i j x y w _ _ h₁ h₂ := by
    unfold insert at h₁ h₂
    rw [List.append_assoc] at h₁ h₂
    exact (force_first (range_inj _ _) h₁).symm.trans (force_first (range_inj _ _) h₂)

theorem Cap.contains {M : ℕ} (h : Cap f n M) (hm : 24 ≤ m) (hr : r+1 ≤ 2^(m/8-3))
    (hn : m + border (m/8) r ≤ n) (hs : M < 2^r) : Contains f n m := by
  have h' : (r+1)*(8*(m/8-3)+19)+24 ≤ n := by
    have hh : 8*(m/8-3)+19 ≤ m := by omega
    have he : 8*(m/8-3)+19 ≤ 8*(m/8)+19 := by omega
    have ht := Nat.mul_le_mul_left r he
    unfold border at hn
    rw [add_mul,one_mul]
    omega
  have hc := h.unified hr h' (by rw [pow_succ];omega)
  have hk : r ≤ 2^(m/8) :=
    (Nat.le_succ r).trans (hr.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  let F := alignedFamily le_rfl hk hn
  have hd : NegativeColor f n (f (blank n)) :=
    ⟨blank n,blank_length _,blank_no (by omega),rfl⟩
  obtain ⟨C⟩ := F.bad_cloud hc hd
  exact F.contains hc ((h _ C).trans_lt (by simpa [BitString] using hs))

theorem border_le {c : ℕ} (hm : 43*c ≤ m) (hr : 1 ≤ r) :
    c * border (m/8) r ≤ (c+1)*(r*m) := by
  have he : 8*(m/8) ≤ m := Nat.mul_div_le ..
  unfold border
  nlinarith only [Nat.mul_le_mul_left (c*r) he,Nat.mul_le_mul_left r hm,Nat.mul_le_mul_left c hr]

theorem exact_uniform {c M : ℕ} (hm : large c ≤ m) (hr : 1 ≤ M.size)
    (hs : M.size+1 ≤ 2^(m/8-3)) :
    ∃ L, forces m M L ∧ (∀ K, forces m M K → L ≤ K) ∧
      c*(M.size*m) ≤ (c+1)*L ∧ c*L ≤ (c+1)*(M.size*m) := by
  have he : forces m M (border (m/8) M.size) := fun _ h =>
    h.contains (by unfold large at hm;omega) hs le_rfl (Nat.size_le.mp le_rfl)
  have hh : ∃ L, forces m M L := ⟨_,he⟩
  have hk : 43*c ≤ m := by
    have ha : 11*(c+1)*(c+2) ≤ m := by unfold large at hm;omega
    have hb : c ≤ c*c := by
      by_cases hc : 0 < c
      · exact Nat.le_mul_of_pos_left _ hc
      omega
    nlinarith only [ha,hb]
  refine ⟨Nat.find hh,Nat.find_spec hh,fun _ h => Nat.find_min' hh h,?_,
    (Nat.mul_le_mul_left _ (Nat.find_min' hh he)).trans (border_le hk hr)⟩
  have hn := Nat.find_spec hh _ (thin_cap (fun _ => M) _)
  simpa using needed_bits hn hm hr

end Suffix

end CloudGeometry

end QGCT.Cycles
