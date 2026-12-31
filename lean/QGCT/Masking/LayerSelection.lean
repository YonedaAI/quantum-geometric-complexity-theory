module

public import QGCT.Masking.NoiseDegree
public import QGCT.Masking.SubsetSelection

/-!
# Two-stage selection of low-degree binary forms

Short sums of evaluations give linear tests. First select a pool of low-degree
forms hitting all nonzero tests. Then compress its size by random linear
combinations. Each compression argument uses finite counting.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Noise

namespace Layers

variable {m k t s : ℕ}

theorem density {p : BitString m → ZMod 2} (hp : FieldLow (s+1) p)
    (he : ∃ x, p x ≠ 0) : Fintype.card (BitString m) ≤ 2^s * #{x | p x ≠ 0} := by
  let f : BooleanFunction m := fun x => bit.symm (p x)
  have hf : Low (s+1) f := FieldLow.boolean (by simpa [f])
  have hw : weight f = #{x | p x ≠ 0} := by
    have hh (z : ZMod 2) : bit.symm z = true ↔ z ≠ 0 := by decide +revert
    simp [weight,f,hh]
  rw [← hw]
  by_contra! h
  obtain ⟨x,hx⟩ := he
  have hz := hf.zero_of_light (by simpa [BitString] using h) x
  exact hx (by simpa [f] using congrArg bit hz)

abbrev Query (m t : ℕ) := Fin t → BitString m × Bool

def trials (m t : ℕ) := (m+1)*t+1

def probe (w : Query m t) (p : BitString m → ZMod 2) :=
  ∑ i, bit (w i).2 * p (w i).1

theorem query_count (m t : ℕ) : Fintype.card (Query m t) < 2^trials m t := by
  simp only [Query,BitString,trials,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool,← pow_succ,← pow_mul]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem select {A : BitString k → BitString m → ZMod 2}
    (ha : ∀ y, FieldLow (s+1) (fun x => A x y)) (t : ℕ) :
    ∃ p : Fin (trials m t * 2^s) → BitString k,
      ∀ w : Query m t, (∃ x, probe w (A x) ≠ 0) →
        ∃ i, probe w (A (p i)) ≠ 0 := by
  classical
  let D (w : Query m t) := univ.filter fun x => probe w (A x) ≠ 0
  obtain ⟨p,hp⟩ := Positions.hits_dense D (by positivity : 0 < 2^s) (query_count m t)
  refine ⟨fun i => Function.uncurry p (finProdFinEquiv.symm i),fun w he => ?_⟩
  have hl : FieldLow (s+1) (fun x => probe w (A x)) := by
    apply FieldLow.sum _ (fun i x => bit (w i).2 * A x (w i).1)
    exact fun i _ => (ha _).post _ (fun a b => mul_sub _ a b)
  obtain ⟨j,l,hjl⟩ := hp w (density hl he)
  exact ⟨finProdFinEquiv (j,l),by simpa using (mem_filter.mp hjl).2⟩

def mix {I : Type*} [Fintype I] (A : I → BitString m → ZMod 2)
    (b : I → Bool) (y : BitString m) := ∑ i, bit (b i) * A i y

theorem mix_probe {I : Type*} [Fintype I] (A : I → BitString m → ZMod 2)
    (b : I → Bool) (w : Query m t) :
    probe w (mix A b) = ∑ i, bit (b i) * probe w (A i) := by
  simp only [mix,probe,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem mix_one (A : Fin k → BitString m → ZMod 2) (i : Fin k) :
    mix A (oneBit i) = A i := by
  funext y
  unfold mix
  rw [Fintype.sum_eq_single i]
  · simp [oneBit]
  exact fun j hj => by simp [oneBit,hj]

theorem mix_linear (A : Fin k → BitString m → ZMod 2) (y : BitString m) :
    FieldLow (1+1) (fun b => mix A b y) := by
  apply FieldLow.sum _ (fun i b => bit (b i) * A i y)
  exact fun i _ => (FieldLow.const 0 (A i y)).mul_linear
    (l := fun b => bit (b i)) (fun _ _ => bit_xor _ _)

def count (m t : ℕ) := trials m t * 2

theorem compress (A : Fin k → BitString m → ZMod 2) (t : ℕ) :
    ∃ p : Fin (count m t) → BitString k,
      ∀ w : Query m t, (∃ i, probe w (A i) ≠ 0) →
        ∃ j, probe w (mix A (p j)) ≠ 0 := by
  obtain ⟨p,hp⟩ := select (s := 1) (A := mix A) (mix_linear A) t
  exact ⟨p,fun w ⟨i,hi⟩ => hp w ⟨oneBit i,by rwa [mix_one]⟩⟩

end Layers

end QGCT.Masking
