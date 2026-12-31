module

public import QGCT.Masking.Joint
public import QGCT.Quantum.QueryBits

/-!
# Coherent query amplitudes as sums of functions of few input bits

The oracle is the reversible Boolean XOR query. The initial vector and
intervening gates are common to all tables. An arbitrary finite workspace
is allowed. After T queries every amplitude is a sum of functions of at
most T entries, so each quadratic measurement uses at most 2T entries.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum

namespace Coherent

variable {n s t : ℕ} {u v : BooleanFunction n → ℂ} {f g : BooleanFunction n}

inductive Expansion (d : ℕ) : (BooleanFunction n → ℂ) → Prop
  | supported (p : BooleanFunction n → ℂ) (S : Finset (BitString n)) (hs : #S ≤ d)
      (hp : ∀ f g, (∀ i ∈ S, f i = g i) → p f = p g) : Expansion d p
  | add {p q : BooleanFunction n → ℂ} (hp : Expansion d p) (hq : Expansion d q) :
      Expansion d (fun x => p x + q x)

theorem Expansion.const (t : ℕ) (c : ℂ) : Expansion (n := n) t (fun _ => c) :=
  .supported _ ∅ (by simp) fun _ _ _ => rfl

theorem Expansion.sum {I : Type*} (S : Finset I) (p : I → BooleanFunction n → ℂ)
    (hp : ∀ i, Expansion t (p i)) : Expansion t (fun x => ∑ i ∈ S, p i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Expansion.const (n := n) t 0
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (hp i).add ih

theorem Expansion.mul (hu : Expansion s u) (hv : Expansion t v) :
    Expansion (s+t) (fun x => u x * v x) := by
  induction hu with
  | add _ _ ih ih' =>
    simp only [add_mul]
    exact ih.add ih'
  | supported p S hs hp =>
    induction hv with
    | add _ _ ih ih' =>
      simp only [mul_add]
      exact ih.add ih'
    | supported q T ht hq =>
      apply Expansion.supported _ (S ∪ T)
        ((card_union_le _ _).trans (Nat.add_le_add hs ht))
      intro f g hh
      exact congrArg₂ (· * ·) (hp _ _ fun _ hi => hh _ (mem_union_left _ hi))
        (hq _ _ fun _ hi => hh _ (mem_union_right _ hi))

theorem Expansion.conj (hu : Expansion t u) :
    Expansion t (fun x => star (u x)) := by
  induction hu with
  | add _ _ ih ih' =>
    simp only [star_add]
    exact ih.add ih'
  | supported p S hs hp => exact .supported _ S hs fun x y he => congrArg star (hp x y he)

theorem Expansion.equal (hu : Expansion t u) (h : Agreement f g t) :
    ∑ a, u (translates f a) = ∑ a, u (translates g a) := by
  induction hu with
  | add _ _ ih ih' => rw [sum_add_distrib,sum_add_distrib,ih,ih']
  | supported p S hs hp =>
    obtain ⟨e,he⟩ := (agreement_iff_markedMatch _ _ _).mp h S hs
    exact Fintype.sum_equiv e _ _ fun a => hp _ _ (he a)

theorem Expansion.choose (hu : Expansion t u) (hv : Expansion t v) (i : BitString n) :
    Expansion (t+1) (fun f => if f i then u f else v f) := by
  have hh (p : Bool → ℂ) : Expansion 1 (fun f : BooleanFunction n => p (f i)) :=
    .supported _ {i} (by simp) fun _ _ h => congrArg p (h i (mem_singleton_self _))
  have he := (hu.mul (hh (fun b => if b then 1 else 0))).add
    (hv.mul (hh (fun b => if b then 0 else 1)))
  convert he using 1
  funext x
  cases x i <;> simp

variable {I Z : Type*} [Fintype I] [Fintype Z]

theorem expansion_linear {p : BooleanFunction n → EuclideanSpace ℂ I}
    (hp : ∀ i, Expansion t (fun f => p f i)) (A : Module.End ℂ (EuclideanSpace ℂ I)) (j : I) :
    Expansion t (fun f => A (p f) j) := by
  classical
  let B := EuclideanSpace.basisFun I ℂ
  have he (f : BooleanFunction n) : A (p f) j = ∑ i, p f i * A (B i) j := by
    have hh := congrArg (fun x => A x j) (B.sum_repr (p f))
    simpa [map_sum,WithLp.ofLp_sum,Finset.sum_apply,EuclideanSpace.basisFun_repr,B] using hh.symm
  simp_rw [he]
  apply Expansion.sum _ (fun i f => p f i * A (B i) j)
  exact fun i => (hp i).mul (Expansion.const 0 _)

abbrev Space (n : ℕ) (Z : Type*) [Fintype Z] := QuerySpace (BitString n) Z
abbrev Gates (n : ℕ) (Z : Type*) [Fintype Z] := ℕ → Space n Z ≃ₗᵢ[ℂ] Space n Z

theorem expansion_state (x : Space n Z) (U : Gates n Z) (t : ℕ)
    (i : (BitString n × Z) × Bool) :
    Expansion t (fun f => queryRun x U (bitOracle Z f) t i) := by
  induction t generalizing i with
  | zero => exact Expansion.const 0 (x i)
  | succ t ih =>
    apply expansion_linear (p := fun f => bitOracle Z f (queryRun x U (bitOracle Z f) t))
      _ (U t).toLinearEquiv.toLinearMap i
    rintro ⟨⟨a,z⟩,b⟩
    have he := (ih ((a,z),!b)).choose (ih ((a,z),b)) a
    convert he using 1
    funext f
    cases h : f a <;> simp [h]

theorem expansion_inner {p : BooleanFunction n → EuclideanSpace ℂ I}
    (hp : ∀ i, Expansion t (fun f => p f i)) (A : Module.End ℂ (EuclideanSpace ℂ I)) :
    Expansion (2*t) (fun f => inner ℂ (p f) (A (p f))) := by
  simp only [two_mul,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Pi.star_apply]
  apply Expansion.sum _ (fun i f => A (p f) i * star (p f i))
  exact fun i => (expansion_linear hp _ _).mul (hp i).conj

def total (f : BooleanFunction n) (x : Space n Z) (U : Gates n Z)
    (A : Module.End ℂ (Space n Z)) (t : ℕ) :=
  ∑ a, prob A (queryRun x U (bitOracle Z (translates f a)) t)

theorem total_equal (h : Agreement f g (2*t)) (x : Space n Z) (U : Gates n Z)
    (A : Module.End ℂ (Space n Z)) : total f x U A t = total g x U A t := by
  have hh := (expansion_inner (p := fun v => queryRun x U (bitOracle Z v) t)
    (expansion_state x U t) A).equal h
  simpa only [total,prob,Complex.re_sum] using congrArg Complex.re hh

def Same (f g : BooleanFunction n) (t : ℕ) : Prop :=
  ∀ (Z : Type) [Fintype Z], ∀ (x : Space n Z), ‖x‖ = 1 → ∀ (U : Gates n Z),
    ∀ (A : Module.End ℂ (Space n Z)), A.IsSymmetric → IsEffect A →
      total f x U A t = total g x U A t

theorem same_of_agreement (h : Agreement f g (2*t)) : Same f g t :=
  fun _ _ x _ U A _ _ => total_equal h x U A

end Coherent

end QGCT.Masking
