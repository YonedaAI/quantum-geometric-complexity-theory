module

public import QGCT.Masking.QueryJointSparse

/-!
# Adding unrestricted coherent measurements at independent precisions

With a bounded number of positive XOR factors and inverse-table-size
error, every positive power is retained. The exact converse does not
require a bound on the number of queries.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Joint

open Magnitude (Tests Signed Enough)
open Mixed (Schedule Band pair)

variable {M N T : Tests} {U V : ℕ → Set ℕ} {A : ℕ → ℕ → Set ℕ}
    {j d n c : ℕ} {a b : ℝ}

variable {W : Schedule}

def full (W : Schedule) (b : ℝ) : Tests :=
  fun n f g => ∀ t, ∀ c ∈ W n t, Free.Agrees f g c t (1/b^n)

def active (W : Schedule) (n : ℕ) :=
  {d | ∃ c ∈ Mixed.doubled W n d, 0 < c}

theorem full_transfer (hb : 2 ≤ b) (hc : 0 < c) :
    Transfers (orders (Mixed.doubled W) c) (full W b) := by
  intro K hK f g hh
  let A (n t : ℕ) := K n ≤ t ∧ c ∈ W n t
  let F n := if h : ∃ t, A n t then h.choose else K n
  have hF (n) : K n ≤ F n := by
    unfold F
    split_ifs with h
    · exact h.choose_spec.1
    exact le_rfl
  have hs := Magnitude.scaled hK (t := F)
    (Eventually.of_forall fun n => (min_le_right ..).trans (hF n))
  have hp : Free.Effective (fun _ => c) F b :=
    ⟨Eventually.of_forall fun _ => hc,(scale_iff_bigO _).mp hs,hb⟩
  apply (Cycles.both_iff.mp (hp.sufficient (d := c) (Eventually.of_forall fun _ => le_rfl))) f g
  filter_upwards [hh] with n hn
  rcases hn with hi|⟨⟨t,ht,hct⟩,hm⟩
  · intro E
    rw [hi,Dense.distance,sub_self,abs_zero,zero_div]
    positivity
  have h : ∃ t, A n t := ⟨t,by omega,hct⟩
  have h' : c ∈ W n (F n) := by
    rw [show F n = h.choose by simp [F,h]]
    exact h.choose_spec.2
  exact hm _ _ h'

theorem full_tolerates (W : Schedule) (hb : 0 < b) :
    Tolerates (active W) (full W b) := by
  refine ⟨2,by norm_num,fun _ => 0,by fun_prop,Eventually.of_forall ?_⟩
  intro n f g hs _ t c hc E
  have hl : ∀ d ≤ 2*t, ∀ xs : Fin d → BitString n, moment g xs ^ c = moment f xs ^ c := by
    intro d hd xs
    rcases Nat.eq_zero_or_pos c with rfl|hc'
    · rw [pow_zero,pow_zero]
    exact congrArg (·^c) (hs d ⟨c,⟨t,hd,hc⟩,hc'⟩ xs).symm
  rw [Dense.distance,Cycles.observed_eq E hl,sub_self,abs_zero,zero_div]
  positivity

theorem unrestricted (hb : 2 ≤ b) (hw : ∀ n t, ∀ c ∈ W n t, c ≤ j) :
    Criterion (active W) (full W b) := by
  refine ⟨?_,full_tolerates W (by linarith)⟩
  apply (Transfers.finite (A := orders (Mixed.doubled W)) (j := j)
    (fun _ hp _ => full_transfer hb hp)).mono
  rintro n d ⟨c,⟨t,ht,hc⟩,hp⟩
  exact ⟨c,hp,hw n t c hc,t,ht,hc⟩

end Coherent.Joint

end QGCT.Masking
