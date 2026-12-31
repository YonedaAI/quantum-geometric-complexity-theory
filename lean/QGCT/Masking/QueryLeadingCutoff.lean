module

public import QGCT.Masking.QueryLeadingUpper
public import QGCT.Masking.QueryLeadingRealization

/-!
# One-sided budgets and partial truth tables

A classical exclusion certificate exists exactly when some pattern
fails to extend. For coherent tests the stronger sparse synthesis
property excludes all positive witnesses through the given order.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Cslib.QueryComplexity
open scoped Classical

namespace Coherent.Leading

open Witness

variable {n N s q p r P : ℕ}

theorem patterns_iff (e : BitString n ≃ Fin N) :
    Patterns n s q ↔ q ∉ Entropy.classicalBudgets e s := by
  constructor
  · rintro h ⟨R,x,hx,hR,hc⟩
    obtain ⟨S,hS,he⟩ := exists_isCertificate_card_eq R x
    have hl : #(S.image e.symm) ≤ q := card_image_le.trans (he.trans_le hc)
    obtain ⟨g,hg,hg'⟩ := h _ hl ((Table.encode e).symm x)
    have hh : R (Table.encode e g) = R x := hS _ (by
      intro i hi
      change g (e.symm i) = x i
      rw [hg _ (mem_image_of_mem _ hi)]
      simp [Table.encode])
    rw [hR g hg',hx] at hh
    contradiction
  intro h S hS f
  let F := Table.circuits n s
  by_contra hv
  apply h
  let R := Table.report e F S
  have hn : f ∉ Table.matching F S := by
    intro hh
    obtain ⟨g,hg,he⟩ := Table.match_iff.mp hh
    exact hv ⟨g,fun i hi => (he i hi).symm,(Table.in_circuits g).mp hg⟩
  have hx : R (Table.encode e f) = true := by simp [R,Table.report,hn]
  have hc : IsCertificate R (Table.encode e f) (S.image e) :=
    fun _ hm => Table.report_reads e F S hm
  exact ⟨R,_,hx,fun g hg => Table.report_refuses e ((Table.in_circuits g).mpr hg) S,
    (certificateComplexityAt_le hc).trans (card_image_le.trans hS)⟩

theorem Sparse.excludes (h : Sparse n s q) : q ∉ Entropy.coherentBudgets n s := by
  rintro ⟨E,⟨g,hg⟩,he⟩
  have hh := Entropy.leakage h.faces E (ε := 0) le_rfl (fun f hf => (he f hf).le) g
  exact hg.not_ge (by simpa using hh)

theorem classical_test (e : BitString (p+r) ≃ Fin N) (hn : p+r+1 ≤ s)
    (hs : 2^p ≤ s) (hu : s < 2^(p+1)) (hr : (p+14)*s < 2^(p+r)) :
    (p+14)*s+1 ∈ Entropy.classicalBudgets e s := by
  obtain ⟨S,_,he⟩ := exists_subset_card_eq (s := (univ : Finset (BitString (p+r))))
    (show (p+14)*s+1 ≤ _ by simpa [rows] using hr)
  obtain ⟨R,g,hg,hR,hc,_⟩ := Table.hard_term e (count hn hs hu)
    (show (p+14)*s < #S by omega)
  exact ⟨R,_,hg,fun f hf => hR f (own_cloud ((Table.in_circuits f).mpr hf)),hc.trans_eq he⟩

theorem classical_bound (hs : 0 < s) (hp : 15*P ≤ p) :
    P*((p+14)*s+1) ≤ (P+1)*(p*s) := by
  linarith only [Nat.mul_le_mul_right s hp,Nat.mul_le_mul_left P hs]

end Coherent.Leading

end QGCT.Masking
