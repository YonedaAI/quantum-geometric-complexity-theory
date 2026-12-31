module

public import QGCT.Catalog.SATDistance

/-!
# A linear loss per menu bit at every negative rejection density

Every candidate that accepts all off-diagonal panel words has a
limited capacity for rejecting diagonal ones. For unequal budgets
these capacities add. A common budget requires product cost at
least distance times residual information, even for unrelated
machines and selected subsets of rejections.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open _root_.Turing Finset

variable {k h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {R : Finset (Name d)}

namespace Paired

variable {L : Set (List Bool)} {c : ℕ} {I : Type*} [Fintype I]

def Allowed (p b : ℕ) (R : Finset (Name d)) :=
  ∃ (k : ℕ) (Q : Type) (_ : Finite Q) (M : MultiTapeTM k Bool Q) (T S : ℕ),
    Clear M p T S R ∧ costBits k Q T S * T ≤ b

theorem Allowed.lower (H : Allowed p b R) (hs : 2^h ≤ R.card) (hh : 0 < h) :
    distance d p * (h-1) < b := by
  obtain ⟨_,_,_,_,_,_,hM,hb⟩ := H
  exact (hM.product hs hh).trans_le hb

theorem Allowed.size (H : Allowed p b R) (ht : b ≤ distance d p * h) :
    R.card ≤ 2^(h+1)-1 := by
  have hl : R.card < 2^(h+1) := by
    by_contra! hn
    exact ht.not_gt (H.lower hn (Nat.succ_pos _))
  omega

theorem of_positive (H : Cheap L m b) (hL : Positive L m)
    (he : span d p = m) : Allowed p b (rejects d p L) := by
  obtain ⟨k,Q,hQ,M,T,S,h,hb⟩ := H
  refine ⟨k,Q,hQ,M,T,S,⟨?_,?_⟩,hb⟩
  · intro i hi
    have hn := (mem_filter.mp hi).2
    simpa [MultiTapeTM.indicator,hn] using h _ ((sample_length p i i).trans he)
  have hh (i j : Name d) (hr : M.Computes (sample p i j) [false]) : i = j := by
    by_contra hn
    have hx := (sample_length p i j).trans he
    have hy := hL _ hx ((sample_sat p i j).mpr hn)
    have hu := (h _ hx).1.unique hr
    simp [MultiTapeTM.indicator,hy] at hu
  exact fun i _ j _ u h₁ h₂ => (hh _ _ h₁).trans (hh _ _ h₂)

theorem sizes (F : Finset (Finset (Name d))) (H : ∀ R ∈ F, Allowed p b R)
    (ht : b ≤ distance d p * h) :
    (F.biUnion id).card ≤ F.card * (2^(h+1)-1) := by
  refine card_biUnion_le.trans ?_
  rw [← smul_eq_mul,← sum_const]
  exact sum_le_sum (fun R hr => (H R hr).size ht)

theorem budgets (R : I → Finset (Name d)) (cost limit : I → ℕ)
    (H : ∀ a, Allowed p (cost a) (R a))
    (ht : ∀ a, cost a ≤ distance d p * limit a) :
    (univ.biUnion R).card ≤ ∑ a, (2^(limit a+1)-1) :=
  card_biUnion_le.trans (sum_le_sum (fun a _ => (H a).size (ht a)))

theorem menu (F : Finset (Finset (Name d))) (H : ∀ R ∈ F, Allowed p b R)
    (hc : F.card ≤ 2^c) (hs : ∀ i, ∃ R ∈ F, i ∈ R) (hd : c < d) :
    distance d p * (d-c-1) < b := by
  by_contra! hn
  have hu : F.biUnion id = univ := by ext i; simp [hs i]
  have ha := (sizes F H hn).trans (Nat.mul_le_mul_right _ hc)
  rw [hu,card_univ,Fintype.card_fin,Nat.sub_add_cancel (by omega : 1 ≤ d-c)] at ha
  have hh := Nat.mul_lt_mul_of_pos_left
    (by have := Nat.two_pow_pos (d-c); omega : 2^(d-c)-1 < 2^(d-c)) (Nat.two_pow_pos c)
  rw [← pow_add,Nat.add_sub_of_le hd.le] at hh
  exact ha.not_gt hh

theorem word_bound (F : Finset (Finset (Name d))) (H : ∀ R ∈ F, Allowed p b R)
    (hc : F.card ≤ 2^c) (hs : ∀ i, ∃ R ∈ F, i ∈ R)
    (he : span d p = m) (hp : p ≤ 15) :
    m * (m-219-16*c) ≤ 32*b := by
  unfold span at he
  by_cases hd : c < d
  · have hl := menu F H hc hs hd
    calc
      _ ≤ (2*distance d p) * (16*(d-c-1)) :=
        Nat.mul_le_mul (by unfold distance; omega) (by omega)
      _ = 32*(distance d p * (d-c-1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hl.le
  simp [Nat.sub_eq_zero_of_le (by omega : m-219 ≤ 16*c)]

end Paired

end QGCT.Catalog.Split
