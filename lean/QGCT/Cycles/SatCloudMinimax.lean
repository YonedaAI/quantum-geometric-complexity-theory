module

public import QGCT.Cycles.SatCloudThin

/-!
# The exact leading constant for universal label restrictions

At cloud cap 2^r−1, the least overhead forcing a literal copy of the
whole suffix table in every binary label is asymptotic to rm. The
converse uses a single explicit density label, with no assumption
about how a putative restriction is obtained.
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

def guaranteed (m r L : ℕ) :=
  ∀ f : Word → Bool, Cap f (m+L) (2^r-1) → Contains f (m+L) m

theorem guarantee {M : ℕ} (h : Cap f n M) (hr : r+1 ≤ 2^b)
    (hs : m/8 ≤ b+1) (hb : 8*b ≤ m) (hn : m+margin (b+1) r ≤ n) (hM : M < 2^r) :
    Contains f n m := by
  have h' : 2 + margin b (r+1) ≤ n := by
    unfold margin at hn ⊢
    nlinarith only [hn,hb,Nat.zero_le r]
  have hm' : 2*M < 2^(r+1) := by rw [pow_succ'];omega
  rcases alternative f (by decide : 2 ≤ 2) (by omega : 2/8 ≤ b) hr h' hm' with
    ⟨_,ht,⟨C⟩⟩|⟨c,hc,_⟩
  · exact False.elim (ht.not_ge (h _ C))
  let F := prefixFamily hs (show r ≤ 2^(b+1) by rw [pow_succ];omega) hn
  have hd : NegativeColor f n c := ⟨blank n,blank_length _,blank_no (by omega),
    hc _ (blank_length _) (blank_no (by omega))⟩
  obtain ⟨C⟩ := F.bad_cloud hc hd
  exact F.contains hc ((h _ C).trans_lt (by simpa [BitString] using hM))

theorem enough (hm : 8 ≤ m) (hr : r+1 ≤ 2^(m/8-1)) :
    guaranteed m r (margin (m/8) r) := by
  intro f hf
  exact guarantee hf hr (by omega) (by omega)
    (by rw [show m/8-1+1 = m/8 by omega]) (Nat.sub_lt (by positivity) (by decide))

theorem required {c L : ℕ} (h : guaranteed m r L) (hm : large c ≤ m) (hr : 1 ≤ r) :
    c*(r*m) ≤ (c+1)*L := by
  have he := h _ (thin_cap (fun _ => 2^r-1) _)
  have hs : 2^r ≤ 2^r-1+1 := by omega
  simpa using thin_lower_length he hm hr hs

theorem sharp_restrictions {c : ℕ} (hc : 0 < c) (hm : large c ≤ m)
    (hr : 18*c ≤ r) (hs : r+1 ≤ 2^(m/8-1)) :
    ∃ L, guaranteed m r L ∧ (∀ K, guaranteed m r K → L ≤ K) ∧
      c*(r*m) ≤ (c+1)*L ∧ c*L ≤ (c+1)*(r*m) := by
  have he := enough (by unfold large at hm;omega : 8 ≤ m) hs
  have hh : ∃ L, guaranteed m r L := ⟨_,he⟩
  exact ⟨Nat.find hh,Nat.find_spec hh,fun _ h => Nat.find_min' hh h,
    required (Nat.find_spec hh) hm (by omega),
    (Nat.mul_le_mul_left _ (Nat.find_min' hh he)).trans (margin_le hm hr)⟩

def forces (m M L : ℕ) := ∀ f : Word → Bool, Cap f (m+L) M → Contains f (m+L) m

theorem needed_bits {M : ℕ → ℕ} (h : Contains (thin M) n m)
    {c : ℕ} (hm : large c ≤ m) (hr : 1 ≤ (M n).size) :
    c*((M n).size*m) ≤ (c+1)*(n-m) := by
  obtain ⟨P,hP,_,ht⟩ := thin_restriction h (by unfold large at hm;omega)
  have hk := Nat.size_le.mpr ht
  have ha : 2*(c+1+1)*overhead (3*(c+1)) ≤ m := by
    change 2*(c+2)*overhead (3*(c+1)) ≤ m
    unfold large at hm
    omega
  apply compare hm hr
  rw [show n-m = P.length by omega]
  exact (Nat.mul_le_mul_right _ hk).trans (core_relative _ ha)

theorem minimax {c M : ℕ} (hc : 0 < c) (hm : large c ≤ m)
    (hr : 18*c ≤ M.size) (hs : M.size+1 ≤ 2^(m/8-1)) :
    ∃ L, forces m M L ∧ (∀ K, forces m M K → L ≤ K) ∧
      c*(M.size*m) ≤ (c+1)*L ∧ c*L ≤ (c+1)*(M.size*m) := by
  have he : forces m M (margin (m/8) M.size) := by
    intro f hf
    have ht : 8 ≤ m := by unfold large at hm;omega
    exact guarantee hf hs (by omega) (by omega) (by rw [show m/8-1+1 = m/8 by omega])
      (Nat.size_le.mp le_rfl)
  have hh : ∃ L, forces m M L := ⟨_,he⟩
  refine ⟨Nat.find hh,Nat.find_spec hh,fun _ h => Nat.find_min' hh h,?_,
    (Nat.mul_le_mul_left _ (Nat.find_min' hh he)).trans (margin_le hm hr)⟩
  have hn := Nat.find_spec hh _ (thin_cap (fun _ => M) _)
  simpa using needed_bits hn hm (by omega)

end Suffix

end CloudGeometry

end QGCT.Cycles
