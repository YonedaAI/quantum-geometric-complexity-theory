module

public import QGCT.Gap.IsolationInversion

/-!
# Simultaneous length and binary-count transfer

For each program computing the disjunction, one ordinary
program on the original inputs saves eleven binary gates
per block and all but one of those gates in total length.
The two savings hold on the same program.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {f : Wire n} {g : Wire r}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

open QGCT.Masking (shift)

theorem lift_program (m : ℕ) {p : Program signature r k} (hp : g ∈ available interpretation p) :
    ∃ q : Program signature (r+7*m) (k+11*m), chain g m ∈ available interpretation q ∧
      q.cost bcost = p.cost bcost + 11*m ∧ q.cost notCost = p.cost notCost := by
  induction m with
  | zero => exact ⟨p,hp,rfl,rfl⟩
  | succ m ih =>
    obtain ⟨q,hq,hb,ht⟩ := ih
    obtain ⟨t,hu,hc⟩ := joined_program (next (r+7*m)) hq
    rw [chain,Nat.mul_succ 11 m,← Nat.add_assoc k]
    refine ⟨t,hu,?_,?_⟩
    · rw [hc,hb]
      change p.cost bcost + 11*m + 3*1 + 8*1 = _
      omega
    rw [hc,ht]
    rfl

theorem recover_program (hg : ¬ Static g) {p : Program signature (r+7*m) k}
    (hp : chain g m ∈ available interpretation p) :
    ∃ j, ∃ q : Program signature r j, g ∈ available interpretation q ∧
      j + 11*m ≤ k+1 ∧ q.cost bcost + 11*m ≤ p.cost bcost := by
  obtain ⟨b,hb⟩ := nonstatic_values hg false
  obtain ⟨u,v,h,hc,hd⟩ := Certificate.recover_at hg hb hp
  obtain ⟨j,q,hq,hu,hv⟩ := h.ordinary
  rw [show (g ∘ shift b) ∘ shift b = g by funext s; simp [shift_cancel]] at hq
  exact ⟨_,q,hq,by omega,by omega⟩

def DualBudget (f : Wire n) (c d : ℕ) :=
  ∃ k, ∃ p : Program signature n k, f ∈ available interpretation p ∧ k ≤ c ∧ p.cost bcost ≤ d

theorem dual_budget (hg : ¬ Static g) (m c d : ℕ) :
    (DualBudget g c d → DualBudget (chain g m) (c+11*m) (d+11*m)) ∧
    (DualBudget (chain g m) (c+11*m) (d+11*m) → DualBudget g (c+1) d) := by
  constructor
  · rintro ⟨k,p,hp,hk,hb⟩
    obtain ⟨q,hq,he,_⟩ := lift_program m hp
    exact ⟨_,q,hq,by omega,by omega⟩
  rintro ⟨k,p,hp,hk,hb⟩
  obtain ⟨j,q,hq,hc,hd⟩ := recover_program hg hp
  exact ⟨_,q,hq,by omega,by omega⟩

theorem certificate_dual (hg : ¬ Static g) (m c d : ℕ) (b : BitString r) (hb : g b = false) :
    Certificate.Precise (Certificate.origin b m)
      (chain g m ∘ shift (Certificate.origin b m)) (c+11*m) (d+11*m) ↔
    Certificate.Precise b (g ∘ shift b) c d := by
  have hu : (g ∘ shift b) (ground r) = false := by
    rwa [Function.comp_apply,show shift b (ground r) = b by funext i; simp [shift,ground]]
  have hh : ¬ Static (g ∘ shift b) := by
    rintro ⟨c,hc⟩
    exact hg ⟨c,by funext s; simpa [shift_cancel] using congrFun hc (shift b s)⟩
  rw [← Certificate.rebase,Certificate.precise_exact hu hh]

end QGCT.Gap.PairTests.Isolation
