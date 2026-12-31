module

public import QGCT.Catalog.SATScreen

/-!
# A weighted counting lemma for the rejection relation

If every set avoiding relations between distinct elements has at
most a elements, then two independent draws land in the relation
with probability at least 1/a. The statement uses integer masses
with no normalization. It is the weighted form of the usual bound
from Turán's theorem, with the diagonal included.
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

namespace Errors

variable {α : Type*} (r : α → α → Prop) (w : α → ℕ) {A : Finset α} {a : ℕ}

def mass (A : Finset α) := ∑ i ∈ A, w i

def degree (A : Finset α) (i : α) := mass w (A.filter (r i))

def energy (A : Finset α) := ∑ i ∈ A, w i * degree r w A i

def Avoids (B : Finset α) := ∀ i ∈ B, ∀ j ∈ B, r i j → i = j

theorem merge {a x y E : ℕ} (h : x^2 ≤ a*E) :
    (x+y)^2 ≤ (a+1)*(E + y^2) := by
  cases a with
  | zero =>
    have hx : x = 0 := by nlinarith
    simp [hx]
  | succ a =>
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos a)
    have hs : 2*x*((a+1)*y) ≤ x^2+((a+1)*y)^2 := by
      nlinarith [sq_nonneg ((x : ℤ) - (a+1)*y)]
    nlinarith only [hs,Nat.mul_le_mul_left (a+1+1) h]

theorem weighted (hs : ∀ {i j}, r i j → r j i) (hr : ∀ i ∈ A, r i i)
    (H : ∀ B ⊆ A, Avoids r B → B.card ≤ a) :
    (mass w A)^2 ≤ a * energy r w A := by
  induction a generalizing A with
  | zero =>
    have he : A = ∅ := by
      by_contra! hn
      obtain ⟨i,hi⟩ := hn
      have hu := H {i} (singleton_subset_iff.mpr hi) (by simp [Avoids])
      simp at hu
    simp [he,mass]
  | succ a ih =>
    rcases A.eq_empty_or_nonempty with he|he
    · simp [he,mass]
    obtain ⟨x,hx,hmin⟩ := exists_min_image A (degree r w A) he
    let N := A.filter (r x)
    let F := A.filter (fun y => ¬ r x y)
    have hf : F ⊆ A := filter_subset _ _
    have hm : mass w N + mass w F = mass w A :=
      sum_filter_add_sum_filter_not A (r x) w
    have hF : ∀ B ⊆ F, Avoids r B → B.card ≤ a := by
      intro B hb hB
      have hu : x ∉ B := fun hx' => (mem_filter.mp (hb hx')).2 (hr x hx)
      have ho : Avoids r (insert x B) := by
        intro i hi j hj hij
        rcases mem_insert.mp hi with hi'|hi' <;> rcases mem_insert.mp hj with hj'|hj'
        · exact hi'.trans hj'.symm
        · exact False.elim ((mem_filter.mp (hb hj')).2 (hi' ▸ hij))
        · exact False.elim ((mem_filter.mp (hb hi')).2 (hj' ▸ hs hij))
        exact hB _ hi' _ hj' hij
      have hh := H _ (insert_subset hx (hb.trans hf)) ho
      rw [card_insert_of_notMem hu] at hh
      omega
    have hu := ih (fun i hi => hr i (hf hi)) hF
    have hc : energy r w F + (mass w N)^2 ≤ energy r w A := by
      unfold energy
      rw [← sum_filter_add_sum_filter_not A (r x) (fun i => w i * degree r w A i),
        Nat.add_comm (∑ _ ∈ A.filter (r x), _)]
      apply Nat.add_le_add
      · apply sum_le_sum
        intro i _
        apply Nat.mul_le_mul_left
        exact sum_le_sum_of_subset (filter_subset_filter _ hf)
      rw [pow_two,show mass w N * mass w N = (∑ i ∈ N, w i)*mass w N from rfl,sum_mul]
      exact sum_le_sum (fun i hi => Nat.mul_le_mul_left _ (hmin i (mem_filter.mp hi).1))
    rw [← hm,Nat.add_comm]
    exact (merge hu).trans (Nat.mul_le_mul_left _ hc)

end Errors

end QGCT.Catalog.Split
