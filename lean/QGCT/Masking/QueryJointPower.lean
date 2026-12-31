module

public import QGCT.Masking.QueryJointLaw

/-!
# Positive transfer from any available power

Each admitted cycle count may be used on an arbitrary set of widths.
The same argument handles individual powered entries and monomial
experiments with geometrically many initial coordinates.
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

variable {W : Schedule} {Q : ℕ → ℕ}

def orders (W : Schedule) (c n : ℕ) := {d | c ∈ W n d}

theorem low (h : ∀ c, 0 < c → 2^(c+1) ≤ b^2 → Transfers (orders W c) M) :
    Transfers (Mixed.admitted W b) M := by
  obtain ⟨j,_,he⟩ := Mixed.cutoff b
  apply (Transfers.finite (A := orders W) (j := j)
    (fun c hp hl => h c hp ((he c hp).mp hl))).mono
  rintro n d ⟨c,hc,hp,hl⟩
  exact ⟨c,hp,(he c hp).mpr hl,hc⟩

theorem seen (h : Mixed.Sees W b M) (hb : 0 < b) :
    Transfers (Mixed.admitted W b) M := by
  apply low
  intro c hp he K hK f g hh
  apply Cycles.boundary_scale hp hK (by norm_num : (0:ℝ) ≤ 2)
    (by positivity) ((Cycles.le_iff hp hb).mpr he)
  filter_upwards [h,hh] with n hn hu
  rcases hu with hi|⟨hm,ht⟩
  · intro xs
    rw [hi,sub_self,abs_zero]
    positivity
  exact hn _ _ ht _ _ hm

theorem compatible (h : Mixed.Compatible W b M) (hb : 0 < b) :
    Criterion (Mixed.admitted W b) M := ⟨seen h.sees hb,high h hb⟩

def sparse (W : Schedule) (Q : ℕ → ℕ) (b : ℝ) : Tests :=
  fun n f g => ∀ t, ∀ c ∈ W n t, Sparsify.Agrees f g c t (Q n) (1/b^n)

theorem sparse_transfers (hq : Sparsify.Geometric Q a) (ha : 1 ≤ a) (hb : 2 ≤ b) :
    Transfers (Mixed.admitted (Mixed.doubled W) (Real.sqrt a*b)) (sparse W Q b) := by
  apply low
  intro c hp he K hK f g hh
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [mul_pow,Real.sq_sqrt (by positivity)] at he
  let A (n t : ℕ) := K n ≤ t ∧ l+1 ∈ W n t
  let F n := if h : ∃ t, A n t then h.choose else K n
  have hF (n) : K n ≤ F n := by
    unfold F
    split_ifs with h
    · exact h.choose_spec.1
    exact le_rfl
  have hs := Magnitude.scaled hK (t := F)
    (Eventually.of_forall fun n => (min_le_right ..).trans (hF n))
  exact (Cycles.both_iff.mp (hq.sufficient hs hb he)) f g (by
    filter_upwards [hh] with n hn
    rcases hn with hi|⟨⟨t,ht,hc⟩,hm⟩
    · intro E _
      rw [hi,Dense.distance,sub_self,abs_zero,zero_div]
      positivity
    have h : ∃ t, A n t := ⟨t,by omega,hc⟩
    have h' : l+1 ∈ W n (F n) := by
      rw [show F n = h.choose by simp [F,h]]
      exact h.choose_spec.2
    exact hm _ _ h')

end Coherent.Joint

end QGCT.Masking
