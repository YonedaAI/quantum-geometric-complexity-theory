module

public import QGCT.Masking.NoisePath

/-!
# Local checks on the update rules

A check compares one predicted bit with its actual translated value.
It may use any Boolean operation on the observed positions. For one
even tensor we require invariance of the check under complementing
all outputs, equivalently equivariance of the predicted bit.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Noise

variable {n s d k r : ℕ} {f g : BooleanFunction n} {ε : ℝ}

theorem EvenClose.bounded (h : EvenClose f g k ε) (hr : (ε * 2^n)^2 ≤ r) :
    Bounded (relative f) (relative g) (2*k) r := by
  intro S hs
  apply variation_le
  intro y
  have hh := (pow_le_pow_left₀ (abs_nonneg _) (h.bias_bound hs y) 2).trans hr
  rw [sq_abs] at hh
  exact_mod_cast hh

namespace Machine

variable (C : Machine n s)

def check (i : Fin n) (j : Fin s) (u : BooleanFunction n) : Bool :=
  u (shift (oneBit i) (C.probe j)) ^^ C.update i j (u ∘ C.probe)

def Local (d : ℕ) : Prop :=
  ∀ i j, ∃ S : Finset (BitString n), #S ≤ d ∧
    ∀ u, C.check i j (clip S u) = C.check i j u

def Equivariant : Prop :=
  ∀ i j u b, C.update i j (fun a => u a ^^ b) = (C.update i j u ^^ b)

def faults (f : BooleanFunction n) (i : Fin n) (j : Fin s) :=
  #{a | C.check i j (translates f a) = true}

theorem check_relative (h : C.Equivariant) (i : Fin n) (j : Fin s)
    (f : BooleanFunction n) (a : BitString n) :
    C.check i j (relative f a) = C.check i j (translates f a) := by
  have he : relative f a = fun x => translates f a x ^^ f a := by
    funext x
    simp [relative,translates,Bool.xor_comm]
  have ht := h i j (translates f a ∘ C.probe) (f a)
  have hs (u v b : Bool) : ((u ^^ b) ^^ (v ^^ b)) = (u ^^ v) := by decide +revert
  rw [check,check,he]
  change (translates f a _ ^^ f a ^^ C.update i j (fun x => translates f a (C.probe x) ^^ f a)) = _
  simp only [Function.comp_apply] at ht
  rw [ht,hs]

theorem count_errors (f : BooleanFunction n) (i : Fin n) :
    #(C.errorSet f i) ≤ ∑ j, C.faults f i j := by
  let D := fun j => univ.filter (fun a => C.check i j (translates f a) = true)
  apply le_trans _ (card_biUnion_le (s := univ) (t := D))
  apply card_le_card
  intro a ha
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (mem_filter.mp ha).2
  refine mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  have he : shift a (shift (oneBit i) (C.probe j)) = shift (shift (oneBit i) a) (C.probe j) :=
    by rw [shift_assoc,shift_comm a]
  rw [check,translates,he]
  have hx (u v : Bool) : u ≠ v → (u ^^ v) = true := by decide +revert
  exact hx _ _ hj

theorem faults_bound (hl : C.Local d) {R P : BitString n → BooleanFunction n}
    (h : Bounded R P d r)
    (hr : ∀ i j a, C.check i j (R a) = C.check i j (translates f a))
    (hp : ∀ i j a, C.check i j (P a) = C.check i j (translates g a))
    (i : Fin n) (j : Fin s) : C.faults f i j ≤ C.faults g i j + r := by
  obtain ⟨S,hs,he⟩ := hl i j
  let p := fun u => if C.check i j u then (1:ℤ) else 0
  have ht (u) : |p u| ≤ 1 := by unfold p; split <;> norm_num
  have hh := (le_abs_self _).trans ((difference_le R P S p ht).trans (h S hs))
  simp only [p,sample,he,hr,hp,sum_boole] at hh
  unfold faults
  omega

theorem tv_faults (hl : C.Local d) (h : TVClose f g d ε) (hr : 2 * ε * 2^n ≤ r)
    (i : Fin n) (j : Fin s) : C.faults f i j ≤ C.faults g i j + r := by
  have hb : Bounded (translates f) (translates g) d r := by
    apply tvClose_iff.mp
    intro S hs
    exact (h S hs).trans ((le_div_iff₀ (by positivity : (0:ℝ) < 2 * 2^n)).mpr
      (by linarith))
  exact C.faults_bound hl hb (fun _ _ _ => rfl) (fun _ _ _ => rfl) i j

theorem even_faults (hl : C.Local (2*k)) (he : C.Equivariant)
    (h : EvenClose f g k ε) (hr : (ε * 2^n)^2 ≤ r)
    (i : Fin n) (j : Fin s) : C.faults f i j ≤ C.faults g i j + r :=
  C.faults_bound hl (h.bounded hr) (fun i j => C.check_relative he i j f)
    (fun i j => C.check_relative he i j g) i j

theorem mistakes_le {q : ℕ} (h : ∀ i j, C.faults f i j ≤ q) :
    C.mistakes f univ ≤ n * (s * q) := by
  apply (sum_le_sum (fun i _ => (C.count_errors f i).trans
    (sum_le_sum (fun j _ => h i j)))).trans
  simp

end Machine

end Noise

end QGCT.Masking
