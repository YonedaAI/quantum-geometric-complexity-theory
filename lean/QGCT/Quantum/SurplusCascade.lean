module

public import QGCT.Quantum.SurplusShared

/-!
# Savings past three different successor gates

If h feeds p then p is forced. Its only successor cannot be s,
since p would be a private predecessor of a reader of the second
variable. Thus either a new gate is reached, or q is forced too.
Every successor of q would then be new.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

namespace QGCT.Quantum.Surplus

variable {n : ℕ} {C : Circuit signature n 1} {E : Finset (Fin n)}
  {A : Finset (Gain C E)} {i j : Fin n} {g h k p q r s t : Fin C.size} {b c : Bool}

namespace Joint

variable (u : Joint A i j g r s h p q)
include u

lemma price_shared : (ready A i j (!bit C g)).card ≤ 6 :=
  u.price_pair u.a.stem u.d.stem ((Fixed.first _ _ _ _).ready u.og u.eg)
    (BothFixed.of_pair u.og.binary u.gate (Fixed.first _ _ _ _) (Fixed.second _ _ _ _))

lemma saturated (hne : p ≠ q) (hk : k ∈ ready A i j (!bit C g)) :
    k = g ∨ k = r ∨ k = s ∨ k = h ∨ k = p ∨ k = q := by
  have he := eq_of_subset_of_card_le u.hits (u.price_shared.trans
    (by rw [u.size,card_pair hne]))
  rw [← he] at hk
  simpa using hk

lemma outward (e : Feeds C h k) : k ≠ g ∧ k ≠ r ∧ k ≠ s ∧ k ≠ h :=
  ⟨((before u.gh).trans (before e)).ne.symm,
   fun he => u.no_return u.a u.eg u.er u.gh (he ▸ e),
   fun he => u.no_return u.d u.dg u.ds u.gh (he ▸ e),
   (before e).ne.symm⟩

lemma through_p (hne : p ≠ q) (eh : Feeds C h p) : False := by
  have hp := u.next_p u.fixed_h u.hr eh
  have hns := u.no_private u.d u.ds (k:=p)
  have ex : ∃ k, Feeds C p k ∧ k ≠ s := by
    by_contra! h'
    obtain ⟨k,e⟩ := u.op.next u.normal
    exact hns (h' k e ▸ e) h' u.op
  obtain ⟨k,e,hks⟩ := ex
  have h₀ := before u.gh
  have h₁ := before eh
  have h₂ := before e
  have h₃ := before u.rp
  have hk : k = q := by
    have := u.saturated hne (hp.ready (u.a.open3 u.er u.rp e) e)
    omega
  subst k
  have hq := u.next_q hp u.ps e
  obtain ⟨t,et⟩ := u.swap.op.next u.normal
  have := u.saturated hne (hq.ready (u.d.open3 u.ds u.sq et) et)
  have := before et
  have := before u.sq
  omega

lemma common : p = q := by
  by_contra hne
  obtain ⟨k,e⟩ := u.oh.next u.normal
  obtain ⟨eg,er,es,eh⟩ := u.outward e
  have hk := u.saturated hne (u.fixed_h.ready (u.a.open3 u.eg u.gh e) e)
  rcases hk with h | h | h | h | h | h
  · exact eg h
  · exact er h
  · exact es h
  · exact eh h
  · exact u.through_p hne (h ▸ e)
  exact u.swap.through_p (Ne.symm hne) (h ▸ e)

end Joint

end QGCT.Quantum.Surplus
