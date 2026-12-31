module

public import QGCT.Catalog.SATMistakes

/-!
# An exponentially large error lower bound at every input length

Even after allowing every cheap candidate to miss positive words,
covering the negative SAT words below the displayed product threshold
forces many distinct false rejections. These are errors of the
conjunction of the affordable candidates.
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

variable {I : Type*} [Fintype I] (L : I → Set (List Bool)) {c r : ℕ}

def Negative (m b : ℕ) :=
  ∀ x : List Bool, x.length = m → x ∉ sat.language → ∃ a, Cheap (L a) m b ∧ x ∉ L a

def Wrong (m b : ℕ) (x : List Bool) :=
  x.length = m ∧ x ∈ sat.language ∧ ∃ a, Cheap (L a) m b ∧ x ∉ L a

theorem scale (hc : Fintype.card I ≤ 2^c) (hr : c+h+r = d)
    (he : (2^d)^2 ≤ Fintype.card I * (2^h-1) * (b+2^d)) :
    (2^r-1)*2^d < b := by
  have hu : Fintype.card I * (2^h-1) < 2^(c+h) := by
    rw [pow_add]
    exact (Nat.mul_le_mul_right _ hc).trans_lt
      (Nat.mul_lt_mul_of_pos_left (by have := Nat.two_pow_pos h; omega) (Nat.two_pow_pos _))
  have hm : 2^(c+h) * (2^r*2^d) = (2^d)^2 := by
    rw [← Nat.mul_assoc,← pow_add,hr,pow_two]
  have hg : 2^r*2^d < b+2^d := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2^(c+h)))
    rw [hm]
    exact he.trans_lt (Nat.mul_lt_mul_of_pos_right hu (Nat.add_pos_right _ (Nat.two_pow_pos _)))
  rw [Nat.sub_mul,Nat.one_mul]
  have hn : 2^d ≤ 2^r*2^d := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  omega

theorem panel (H : Negative L (span d p) b) (hc : Fintype.card I ≤ 2^c)
    (hr : c+h+r = d) (hb : b < 8*(h*(h-1))) :
    ∃ E : Finset (List Bool), (∀ x ∈ E, Wrong L (span d p) b x) ∧
      (2^r-1)*2^d < E.card := by
  have he : Reached L p b (univ : Finset (Name d)) :=
    fun i _ => H _ (sample_length p i i) (by simp [sample_sat])
  obtain ⟨E,hE,he⟩ := all_negative L he hb
  exact ⟨E,hE,scale hc hr he⟩

theorem robust (H : Negative L m b) (hc : Fintype.card I ≤ 2^c)
    (hb : 32*b < (m-219-16*(c+r))^2) :
    ∃ E : Finset (List Bool), (∀ x ∈ E, Wrong L m b x) ∧
      (2^r-1)*2^((m-203)/16) < E.card := by
  have hq : 0 < m-219-16*(c+r) := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn] at hb
    simp at hb
  obtain ⟨d,p,he,_,hd⟩ := exact_length (show 203 ≤ m by omega)
  let t := d-c-r
  have hu : 32*b < 32*(8*(t*(t-1))) := by
    calc
      _ < (m-219-16*(c+r))^2 := hb
      _ ≤ (16*(t-1))^2 := Nat.pow_le_pow_left (by unfold t; omega) _
      _ = 32*(8*((t-1)*(t-1))) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
  subst m
  obtain ⟨E,hE,hc⟩ := panel L H hc (show c+t+r = d by unfold t; omega)
    (lt_of_mul_lt_mul_left hu (by omega))
  exact ⟨E,hE,(Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
    (show (span d p-203)/16 ≤ d by omega))).trans_lt hc⟩

end Errors

end QGCT.Catalog.Split
