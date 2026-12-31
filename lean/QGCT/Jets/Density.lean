module

public import QGCT.Jets.Sampling
public import QGCT.Jets.Interpolation

/-!
# Zariski density for integer-time measurements

Every polynomial identity on a tail of the frames is an identity
on all real assignments, provided every rung has positive mass.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology Classical

namespace QGCT.Jets

def degreeLE (d : ℕ) (P : Expr) := ∀ e ∈ P, e.2.length ≤ d

theorem some_degree (P : Expr) : ∃ d, degreeLE d P := by
  induction P with
  | nil => exact ⟨0,by simp [degreeLE]⟩
  | cons e P ih =>
    obtain ⟨d,hd⟩ := ih
    refine ⟨max e.2.length d,fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl|h
    · exact le_max_left _ _
    exact (hd _ h).trans (le_max_right _ _)

theorem degree_split {P : Expr} {d : ℕ} (hp : degreeLE (d+1) P) :
    ∃ Q R : Expr, pureDeg (d+1) Q ∧ degreeLE d R ∧
      ∀ f, reduce P f = reduce Q f + reduce R f := by
  induction P with
  | nil => exact ⟨[],[],by simp [pureDeg],by simp [degreeLE],fun _ => by simp⟩
  | cons e P ih =>
    obtain ⟨Q,R,hq,hR,he⟩ := ih fun _ hh => hp _ (List.mem_cons_of_mem _ hh)
    rcases e with ⟨c,w⟩
    have hw : w.length ≤ d+1 := hp _ List.mem_cons_self
    by_cases ht : w.length = d+1
    · refine ⟨(c,w)::Q,R,?_,hR,fun f => by rw [reduce_cons,reduce_cons,he,add_assoc]⟩
      simpa [pureDeg,ht] using hq
    refine ⟨Q,(c,w)::R,hq,?_,fun f => by rw [reduce_cons,reduce_cons,he]; ring⟩
    simpa [degreeLE,show w.length ≤ d by omega] using hR

variable {p g : ℕ → ℝ} {A : Axis}

theorem Law.dense (h : Law p g) (A : Axis) (hp : ∀ k, 0 < p k)
    (hdir : Rich (A.direction g)) {P : Expr}
    (hz : ∀ᶠ m in atTop, value P (snapshot p g A m) = 0) (v : ℕ → ℝ) :
    value P v = 0 := by
  obtain ⟨d,hd⟩ := some_degree P
  induction d generalizing P with
  | zero =>
    obtain ⟨m,hm⟩ := hz.exists
    rw [← hm]
    apply reduce_congr
    intro e he
    rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (hd _ he))]
    rfl
  | succ d ih =>
    obtain ⟨Q,R,hq,hR,he⟩ := degree_split hd
    have hv (x : ℕ → ℝ) : value Q x = 0 := by
      apply rigidity A h hp hdir hq
      intro t ht
      have hn : 0 ≤ t := A.pos ht
      have hr : weightAt p g A R t = 0 := by
        apply reduce_zero
        exact fun e hm => lower_vanish A g ht (Nat.lt_succ_of_le (hR _ hm)) p
      have hx := h.extraction A hz hn
      rw [weightAt,he,show reduce R (fun w => atom p g A w t) = 0 from hr,add_zero] at hx
      exact hx
    have hsplit (x : ℕ → ℝ) : value P x = value R x := by
      change reduce P _ = reduce R _
      rw [he,show reduce Q (product x) = 0 from hv x,zero_add]
    simp only [hsplit] at hz ⊢
    exact ih hz hR

end QGCT.Jets
