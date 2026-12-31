module

public import QGCT.Catalog.SATMachine

/-!
# One-sided menus with independent machines and instance-dependent choices

A collection of machines is allowed to reject different parts of
the diagonal. The machines may have different tape counts, state
sets, time bounds and space bounds. Only selected rejecting runs are
charged. An index of c bits can save at most c address levels.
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

variable {c : ℕ}

def Affordable (p b : ℕ) (R : Finset (Name d)) :=
  ∃ (k : ℕ) (Q : Type) (_ : Finite Q) (M : MultiTapeTM k Bool Q) (T S : ℕ),
    Rejects M p T S R ∧ costBits k Q T S * T ≤ b

def Menu (d p c b : ℕ) :=
  ∃ F : Finset (Finset (Name d)), F.card ≤ 2^c ∧
    (∀ R ∈ F, Affordable p b R) ∧ ∀ i, ∃ R ∈ F, i ∈ R

theorem Affordable.lower (hR : Affordable p b R) (hh : 2^h ≤ R.card) :
    8 * (h * (h-1)) ≤ b := by
  obtain ⟨_,_,_,_,_,_,he,hb⟩ := hR
  exact (he.product hh).trans hb

theorem Affordable.square (hR : Affordable p b R) (hh : 2^h ≤ R.card) :
    (16*(h-1))^2 ≤ 32*b := by
  obtain ⟨_,_,_,_,_,_,he,hb⟩ := hR
  exact (he.square hh).trans (Nat.mul_le_mul_left _ hb)

theorem Menu.large (H : Menu d p c b) :
    ∃ R : Finset (Name d), Affordable p b R ∧ 2^(d-c) ≤ R.card := by
  obtain ⟨F,hF,hb,hs⟩ := H
  obtain ⟨X,hX,hi⟩ := hs ⟨0,Nat.two_pow_pos _⟩
  obtain ⟨R,hR,hmax⟩ := exists_max_image F Finset.card ⟨X,hX⟩
  refine ⟨R,hb R hR,?_⟩
  by_cases hc : c ≤ d
  · have he : F.biUnion id = univ := by
      ext i
      simp [hs i]
    have hu : 2^d ≤ 2^c * R.card := by
      calc
        _ = (F.biUnion id).card := by simp [he,Name]
        _ ≤ ∑ A ∈ F, A.card := card_biUnion_le
        _ ≤ ∑ _ ∈ F, R.card := sum_le_sum hmax
        _ = F.card * R.card := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ hF
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos c)
    rw [← pow_add,Nat.add_sub_of_le hc]
    exact hu
  rw [Nat.sub_eq_zero_of_le (by omega),pow_zero]
  exact (show 1 ≤ X.card from card_pos.mpr ⟨_,hi⟩).trans (hmax _ hX)

theorem Menu.bound (H : Menu d p c b) :
    8 * ((d-c) * (d-c-1)) ≤ b := by
  obtain ⟨_,hR,hh⟩ := H.large
  exact hR.lower hh

theorem Menu.product (H : Menu d p c b) (he : span d p = m) (hp : p ≤ 15) :
    (m-219-16*c)^2 ≤ 32*b := by
  obtain ⟨_,hR,hh⟩ := H.large
  unfold span at he
  exact (Nat.pow_le_pow_left (by omega : m-219-16*c ≤ 16*(d-c-1)) 2).trans (hR.square hh)

theorem no_menu (hc : 32*b < (m-219-16*c)^2) :
    ∃ d p, span d p = m ∧ ¬ Menu d p c b := by
  have hm : 203 ≤ m := by
    by_contra! h
    rw [Nat.sub_eq_zero_of_le (by omega : m ≤ 219),Nat.zero_sub] at hc
    simp at hc
  obtain ⟨d,p,he,hp,_⟩ := exact_length hm
  exact ⟨d,p,he,fun h => hc.not_ge (h.product he hp)⟩

end QGCT.Catalog.Split
