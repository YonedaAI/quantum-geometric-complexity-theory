module

public import QGCT.Cycles.SatCloudPairPrefix

/-!
# A nearly full terminal block with an odd truth count

Every prefix recovered by the witness-statistic law has odd parity
on the same large block of terminal coordinates. The polarity of
the label does not affect this odd count.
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

def OddEnd (f : Word → Bool) (n m : ℕ) :=
  ∃ P : Word, P.length + m = n ∧ total m (fun x => f (P ++ x)) = 1

theorem total_cut {g : Word → Bool} (h : total k g = 1) (hm : m ≤ k) :
    ∃ y : Word, y.length + m = k ∧ total m (fun x => g (y ++ x)) = 1 := by
  induction k generalizing g with
  | zero =>
    obtain rfl : m = 0 := by omega
    exact ⟨[],rfl,h⟩
  | succ k ih =>
    by_cases he : m = k+1
    · exact ⟨[],by simpa using he,by simpa only [List.nil_append,he] using h⟩
    have hh : ∃ b, total k (fun x => g (b::x)) = 1 := by
      rw [total_cons] at h
      by_contra! hz
      have hf := Bool.eq_false_iff.mpr (hz false)
      have ht := Bool.eq_false_iff.mpr (hz true)
      rw [hf,ht] at h
      exact Bool.false_ne_true h
    obtain ⟨b,hb⟩ := hh
    obtain ⟨y,hy,ht⟩ := ih hb (by omega)
    exact ⟨b::y,by simp;omega,ht⟩

theorem OddEnd.shrink (h : OddEnd f n k) (hm : m ≤ k) : OddEnd f n m := by
  obtain ⟨P,hP,hk⟩ := h
  obtain ⟨y,hy,he⟩ := total_cut hk hm
  exact ⟨P ++ y,by rw [List.length_append];omega,by simpa only [List.append_assoc] using he⟩

theorem raw_total {g h : Word → Bool} {c : Bool} (hm : 1 ≤ m)
    (he : ∀ x : Word, x.length = m → (g x = true ↔ h x ≠ c)) :
    total m h = total m g := by
  have hh (x : Word) (hx : x.length = m) : h x = g x + c := by
    have ht := he x hx
    cases hg : g x <;> cases hh : h x <;> cases c <;>
      rw [hg,hh] at ht <;> first | rfl | exact False.elim ((by decide : ¬ _) ht)
  have ht : total m h = total m (fun x => g x + c) :=
    sum_congr rfl fun u _ => hh _ (List.length_ofFn (f := u))
  rw [ht,total_add]
  cases m with
  | zero => omega
  | succ m => rw [total_constant,add_zero]

def margin (b r : ℕ) := extent b r + 33

theorem odd_block (hb : 1 ≤ b) (hr : r < 2^b) (hn : margin b r+1 ≤ n) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ n ≤ k + margin b r ∧
      ∀ z : BitString r, (pre b (n-k) z).length + k = n ∧
        total k (fun x => decide (pre b (n-k) z ++ x ∈ sat.language)) = 1 := by
  unfold margin at hn
  obtain ⟨k,hk,hu,ht,he⟩ := symmetric_window (n-(extent b r+24)) (by omega)
  refine ⟨k,hk,by omega,by unfold margin;omega,fun z => ⟨?_,?_⟩⟩
  · rw [pre_length _ hr (by omega)]
    omega
  have hh (x : Word) :
      decide (pre b (n-k) z ++ x ∈ sat.language) = conditioned (restriction b z) x := by
    rw [Bool.eq_iff_iff,decide_eq_true_iff]
    exact pre_semantics ..
  simp only [hh]
  exact he _ (symmetric z hb hr)

theorem recover {c : Bool} {L : ℕ} {z : BitString r} (hr : r < 2^b)
    (hl : (pre b L z).length + k = n) (hk : 1 ≤ k)
    (hs : total k (fun x => decide (pre b L z ++ x ∈ sat.language)) = 1)
    (h : Law f n c (first r) z) :
    total k (fun x => f (pre b L z ++ x)) = 1 := by
  refine Eq.trans (raw_total (c := c) hk ?_) hs
  intro x hx
  rw [decide_eq_true_iff]
  exact h _ (by rw [List.length_append,hx,hl]) (fun _ hw => pre_forced hr hw)

theorem cap_odd_blocks {M : ℕ} (h : Cap f n M) (hb : 1 ≤ b) (hr : r < 2^b)
    (hn : margin b r+1 ≤ n) (hs : M < 2^r) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ n ≤ k + margin b r ∧
      ∃ E : Finset (BitString r), E.card ≤ M ∧
        ∀ z ∉ E, (pre b (n-k) z).length + k = n ∧ total k (fun x => f (pre b (n-k) z ++ x)) = 1 := by
  have hu : (r+1)*(8*b+19)+24 ≤ n := by
    unfold margin extent at hn
    nlinarith only [hn,Nat.zero_le r,Nat.zero_le b]
  obtain ⟨_,hE⟩ := h.uniform_first hr hu hs
  obtain ⟨k,hk,ht,he,hy⟩ := odd_block hb hr hn
  refine ⟨k,hk,ht,he,_,hE,fun z hz => ⟨(hy z).1,?_⟩⟩
  exact recover (c := f (blank n)) hr (hy z).1 hk (hy z).2
    (Classical.byContradiction fun hn => hz (mem_filter.mpr ⟨mem_univ _,hn⟩))

theorem cap_odd {M : ℕ} (h : Cap f n M) (hb : 1 ≤ b) (hr : r < 2^b)
    (hn : margin b r+1 ≤ n) (hs : M < 2^r) : OddEnd f n (n-margin b r) := by
  obtain ⟨k,hk,ht,he,E,hE,hy⟩ := cap_odd_blocks h hb hr hn hs
  obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card
    (show E.card < (univ : Finset (BitString r)).card by simpa [BitString] using hE.trans_lt hs)
  exact OddEnd.shrink (k := k) ⟨_,hy z hz⟩ (by omega)

theorem even_cloud {M : ℕ} (hb : 1 ≤ b) (hr : r < 2^b)
    (hn : margin b r+1 ≤ n) (hs : M < 2^r) (he : ¬ OddEnd f n (n-margin b r)) :
    ∃ t > M, Nonempty (Cloud f n t) := by
  by_contra hw
  exact he (cap_odd (fun _ C => le_of_not_gt fun h => hw ⟨_,h,⟨C⟩⟩) hb hr hn hs)

end Census

end Suffix

end CloudGeometry

end QGCT.Cycles
