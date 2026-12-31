module

public import QGCT.TraceRank.Width

/-!
# Four separated terms for each paired trace summand
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.TraceRank

variable {X Y : Type*} {f g : X → Y → ℂ} {k l : ℕ}
open Langlands.Arithmetic Alignment Pairing

variable {I : Type*} [LinearOrder I] [Fintype I] {o i : I} (u : X → I → Bool) (v : Y → I → Bool)

/-- Parity queries factor when a truth table is given as two exclusive-or shares. -/
def difference (x : X) (y : Y) (j : I) : Bool := u x j ^^ v y j

omit [Fintype I] [LinearOrder I] in
theorem char_width (S : Finset I) :
    Width (fun x y => walsh (difference u v x y) S) 1 := by
  exact (atom (fun x => walsh (u x) S) (fun y => walsh (v y) S)).replace
    fun x y => (Quadrature.walsh_xor (u x) (v y) S).symm

omit [Fintype I] [LinearOrder I] in
theorem sign_width (i : I) :
    Width (fun x y => phaseSign (difference u v x y i)) 1 := by
  simp only [difference,phaseSign_xor]
  exact atom (fun x => phaseSign (u x i)) (fun y => phaseSign (v y i))

omit [Fintype I] in
theorem char_at (hi : i ≠ o) (f : I → Bool) (S : Finset I) :
    walsh f S * walsh (reference o f i) S =
      (1 + (-1) * phaseSign (f i)) * (1/2 * walsh f (S.filter (fun j => i < j))) +
      (1 + phaseSign (f i)) * (1/2 * phaseSign (decide (i ∈ S)) * walsh f S) := by
  by_cases hf : f i = true
  · have hh : walsh f S * walsh (reference o f i) S =
        walsh f (S.filter fun j => i < j) := by
      rw [walsh,walsh,walsh,← prod_mul_distrib,prod_filter]
      apply prod_congr rfl
      intro j _
      by_cases e : j ≤ i
      · rw [reference,ite_eq_right hi,ite_eq_left hf]
        simp [e,not_lt.mpr e,← sq,phaseSign_sq]
      · simp [reference,hi,hf,e,lt_of_not_ge e,phaseSign]
    rw [hh,hf]
    norm_num [phaseSign]
    ring
  · have hh : walsh (reference o f i) S = phaseSign (decide (i ∈ S)) := by
      rw [walsh]
      simp [reference,hi,hf,phaseSign,prod_ite_eq']
    rw [hh,Bool.eq_false_iff.mpr hf]
    rw [show phaseSign false = 1 from rfl]
    ring

omit [Fintype I] in
theorem term_width (hi : i ≠ o) (S : Finset I) :
    Width (fun x y => walsh (difference u v x y) S *
      walsh (reference o (difference u v x y) i) S) 4 := by
  have h := sign_width u v i
  have one := const (X := X) (Y := Y) 1
  have hr := (one.add (h.scale (-1))).mul
    ((char_width u v (S.filter fun j => i < j)).scale (1/2))
  have ht := (one.add h).mul ((char_width u v S).scale (1/2 * phaseSign (decide (i ∈ S))))
  exact (hr.add ht).replace fun _ _ => (char_at hi _ _).symm

theorem trace_width (o : I) (S : Finset I) :
    Width (fun x y => tracePair o (difference u v x y) S) ((rows o).card * 4) := by
  simp only [tracePair,mul_sum]
  exact add_many (rows o)
    (fun i x y => walsh (difference u v x y) S * walsh (reference o (difference u v x y) i) S)
    (fun _ hi => term_width u v (in_rows.mp hi) S)
end QGCT.TraceRank
