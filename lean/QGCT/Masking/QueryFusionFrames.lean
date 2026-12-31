module

public import QGCT.Masking.QueryFusionRoute

/-!
# A quadratic measurement relation stable under passing to the quotient

Comparisons are normalized by the number of hidden shift tuples.
The mode index of the coherent frame is preserved, even though the
observable functions and their translate spaces change.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion

open Mixed (Schedule Band pair)
open Magnitude (Signed Enough)
open Joint (union)

variable {α a b v : ℝ} {n m r c d k j : ℕ} {M N : Magnitude.Tests}
    {U V : ℕ → Set ℕ} {W X : Schedule} {D Q : ℕ → ℕ}

open Sparsify (ListFrame)
open Cycles (row)
open Fingerprint (character)
open Noise (diff)
open QGCT.Langlands.Arithmetic

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {I : Type} [Fintype I] {s t q l : ℕ} {f g : BooleanFunction n} {ε : ℝ}

theorem average_shift (P : Chart n m) (F : (Fin c → BitString m) → ℝ) :
    (∑ x : Fin c → BitString n, F (P.drop ∘ x)) / (2^n)^c =
      (∑ y, F y) / (2^m)^c := by
  let T {k : ℕ} (x : Fin c → BitString k) :=
    Equiv.piCongrRight (fun i => Rigidity.translate (x i))
  have ha (y : Fin c → BitString m) :
      ∑ x : Fin c → BitString n, F (fun i => shift (P.drop (x i)) (y i)) = ∑ x, F (P.drop ∘ x) := by
    apply Fintype.sum_equiv (T (P.lift ∘ y))
    intro x
    apply congrArg F
    funext i
    change _ = P.drop (shift (P.lift (y i)) (x i))
    rw [P.down,P.section_id,shift_comm]
  have hb (x : Fin c → BitString n) :
      ∑ y : Fin c → BitString m, F (fun i => shift (P.drop (x i)) (y i)) = ∑ y, F y :=
    Fintype.sum_equiv (T (P.drop ∘ x)) _ _ (fun _ => rfl)
  have hc := sum_congr (s₁ := univ) rfl fun y _ => ha y
  rw [sum_comm] at hc
  simp only [hb,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at hc
  rw [div_eq_div_iff (by positivity) (by positivity),mul_comm,mul_comm _ (((2:ℝ)^n)^c)]
  exact hc.symm

def score (D E : ListFrame n t I H) (f : BooleanFunction n) (c : ℕ) :=
  (∑ x, (inner ℂ (D.value (row f c x)) (E.value (row f c x))).re) / (2^n)^c

def Frames (f g : BooleanFunction n) (c t q : ℕ) (ε : ℝ) :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H],
    ∀ s ≤ 2^q, ∀ D E : ListFrame n t (Fin s) H, score D E f c - score D E g c ≤ 8*ε

theorem Frames.raw (h : Frames f g c t q ε) [FiniteDimensional ℂ H]
    (hs : s ≤ 2^q) (D E : ListFrame n t (Fin s) H) :
    D.cross (ListFrame.contrast (row f c) (row g c)) E ≤ 8*ε*(2^n)^c := by
  have hh := h s hs D E
  rw [score,score,← sub_div,div_le_iff₀ (by positivity)] at hh
  exact hh

theorem from_sparse (h : Sparsify.Agrees f g c t (q+4) ε) :
    Frames f g c t q ε := by
  intro H _ _ _ s hs D E
  obtain ⟨F,hF,hh⟩ := D.choice E (ListFrame.contrast (row f c) (row g c)) hs
  have hu := h.symm F hF
  rw [Dense.distance,div_le_iff₀ (by positivity)] at hu
  rw [score,score,← sub_div,div_le_iff₀ (by positivity),mul_assoc]
  exact hh.trans (mul_le_mul_of_nonneg_left hu (by norm_num))

theorem Frames.diff (h : Frames f g c t q ε) (x : BitString n) (hk : 2*k ≤ t) :
    Frames (Noise.diff f x) (Noise.diff g x) c k q ε := by
  intro H _ _ _ s hs D E
  obtain ⟨D',hd⟩ := (difference_route x hk).frame D
  obtain ⟨E',he⟩ := (difference_route x hk).frame E
  simpa only [score,hd,he,row_difference] using h _ hs D' E'

theorem score_project (P : Chart n m) (u : BooleanFunction m)
    (D E : ListFrame m t I H) (D' E' : ListFrame n t I H)
    (hd : ∀ f, D'.value f = D.value (f ∘ P.lift))
    (he : ∀ f, E'.value f = E.value (f ∘ P.lift)) :
    score D' E' (u ∘ P.drop) c = score D E u c := by
  simp only [score,hd,he,row_project]
  exact average_shift P (fun a => (inner ℂ (D.value (row u c a)) (E.value (row u c a))).re)

theorem Frames.descend (h : Frames f g c t q ε) {P : Chart n m} (hf : P.Fixed f) (hg : P.Fixed g) :
    Frames (f ∘ P.lift) (g ∘ P.lift) c t q ε := by
  intro H _ _ _ s hs D E
  obtain ⟨D',hd⟩ := (project_route P t).frame D
  obtain ⟨E',he⟩ := (project_route P t).frame E
  rw [← score_project P _ _ _ _ _ hd he,← score_project P (g ∘ P.lift) _ _ _ _ hd he,
    hf.rep,hg.rep]
  exact h _ hs D' E'

end Coherent.Quotients.Fusion

end QGCT.Masking
