module

public import QGCT.Masking.LayerSelection

/-!
# Short tests on tensors of linear forms

A rank-one tensor gives an inexpensive function of small Boolean degree.
The chosen linear combinations detect all short tests visible to the full
tensor space. Its dimension is the product of the block lengths.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Noise

namespace Layers

variable {m k t s l : ℕ}

abbrev Index (s l : ℕ) := Fin s → Fin l

def spike (i : Index s l) : BitString (s*l) :=
  fun x => decide ((finProdFinEquiv.symm x).2 = i (finProdFinEquiv.symm x).1)

def factor (a : BitString (s*l)) (j : Fin s) (y : BitString (s*l)) :=
  ∑ u : Fin l, bit (a (finProdFinEquiv (j,u))) * bit (y (finProdFinEquiv (j,u)))

def atom (a y : BitString (s*l)) := ∏ j, factor a j y

theorem atom_comm (a y : BitString (s*l)) : atom a y = atom y a := by
  simp only [atom,factor,mul_comm]

theorem factor_spike (i j : Index s l) (u : Fin s) :
    factor (spike i) u (spike j) = if i u = j u then 1 else 0 := by
  unfold factor
  rw [Fintype.sum_eq_single (i u)]
  · split <;> rename_i h <;> simp [spike,h]
  exact fun v hv => by simp [spike,hv]

theorem atom_spike (i j : Index s l) :
    atom (spike i) (spike j) = if i = j then 1 else 0 := by
  split
  · subst j
    simp [atom,factor_spike]
  next h =>
    obtain ⟨u,hu⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ u) (by simp [factor_spike,hu])

theorem factor_shift (a : BitString (s*l)) (j : Fin s) (v y : BitString (s*l)) :
    factor a j (shift v y) = factor a j y + factor a j v := by
  simp [factor,shift,bit_xor,mul_add,sum_add_distrib]

theorem atom_low (a : BitString (s*l)) : FieldLow (s+1) (atom a) := by
  have hh (U : Finset (Fin s)) : FieldLow (#U+1) (fun y => ∏ j ∈ U, factor a j y) := by
    induction U using Finset.induction_on with
    | empty => simpa using (FieldLow.const (n := s*l) 0 (1:ZMod 2))
    | @insert i U hi ih =>
      simp only [card_insert_of_notMem hi,prod_insert hi]
      exact ih.mul_linear (factor_shift a i)
  unfold atom
  simpa using hh univ

theorem mix_low {I : Type*} [Fintype I] {A : I → BitString m → ZMod 2}
    (ha : ∀ i, FieldLow k (A i)) (b : I → Bool) :
    FieldLow k (mix A b) := by
  apply FieldLow.sum _ (fun i x => bit (b i) * A i x)
  exact fun i _ => (ha _).post _ (fun x y => mul_sub _ x y)

def payload (h : Index s l → Bool) : BitString (s*l) → ZMod 2 :=
  mix (fun i => atom (spike i)) h

theorem payload_low (h : Index s l → Bool) : FieldLow (s+1) (payload h) :=
  mix_low (fun _ => atom_low _) h

theorem payload_read (h : Index s l → Bool) (i : Index s l) :
    payload h (spike i) = bit (h i) := by
  simp [payload,mix,atom_spike]

def pool (s l t : ℕ) := trials (s*l) t * 2^s

structure Forms (s l t : ℕ) where
  seeds : Fin (pool s l t) → BitString (s*l)
  weights : Fin (count (s*l) t) → BitString (pool s l t)

def Forms.row (F : Forms s l t) (j : Fin (count (s*l) t)) : BitString (s*l) → ZMod 2 :=
  mix (fun i => atom (F.seeds i)) (F.weights j)

theorem Forms.low (F : Forms s l t) (j : Fin (count (s*l) t)) :
    FieldLow (s+1) (F.row j) :=
  mix_low (fun _ => atom_low _) _

def Forms.Detects (F : Forms s l t) : Prop :=
  ∀ w : Query (s*l) t, ∀ h : Index s l → Bool, probe w (payload h) ≠ 0 →
    ∃ j, probe w (F.row j) ≠ 0

theorem forms_exist (s l t : ℕ) : ∃ F : Forms s l t, F.Detects := by
  have hl (y : BitString (s*l)) : FieldLow (s+1) (fun a => atom a y) := by
    simp_rw [atom_comm _ y]
    exact atom_low y
  obtain ⟨p,hp⟩ := select (A := atom (s := s) (l := l)) hl t
  obtain ⟨b,hb⟩ := compress (fun i => atom (p i)) t
  refine ⟨⟨p,b⟩,fun w h he => hb w (hp w ?_)⟩
  by_contra! hn
  apply he
  simp [payload,mix_probe,hn]

end Layers

end QGCT.Masking
