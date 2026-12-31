module

public import QGCT.Gap.ExactOrPath

/-!
# Rigidity of the two pinning counts

If every positive count were at most three, signed
counts of four would require a duplicated cold polarity
somewhere. Otherwise the three selector paths would be
suppressed on every favored pin, contradicting the
four units of fanout excess forced by the block promise.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.ExactOr

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

open Certificate
open QGCT.Masking (shift)
variable {D : BitString n → Prop} {P : Scheme D} {f x y z u v w : Wire n}
  {A : Book n} {G : Finset (Wire n)} {ρ σ : Slice n r}
  {e : Vertex ⊕ Fin r ≃ Fin n} {g : Wire r} {hg : g (ground r) = false}
  {R : BitString r → Prop} {a b : BitString r} {p q : Row} {i j l : Vertex}

variable {B : First P f e}

def signed (P : Scheme D) (ρ : Slice n r) :=
  (∑ x ∈ coldSet ρ P, P.excess x) + losses ρ P

structure Tight (P : Scheme D) (A : Book n) (e : Vertex ⊕ Fin r ≃ Fin n)
    (hg : g (ground r) = false) : Prop where
  signs : ∀ p, seven p = false → 4 ≤ signed P (cofactor e g hg p) →
    SingleSign P A (cofactor e g hg p)
  budget : ∀ p, seven p = false → positive P A (cofactor e g hg p) ≤ 3

theorem selectors_forced (h : UsesBlock P A e) (ht : P.Trimmed f) (hf : Shows e (Negative g) f)
    (hc : Tight P A e hg) (B : First P f e) : B.early = selectors := by
  apply B.three ht hf
  by_contra! hn
  let ρ := cofactor e g hg (ground 7)
  have hs : 4 ≤ signed P ρ := by
    apply le_trans (show 4 ≤ B.early.card from hn)
    apply le_trans _ (Nat.le_add_right _ _)
    exact fork_credit B ht hf (S:=ρ.Cold) (fun i hi =>
      (responsive_zero ht hf (mem_early.mp hi)).frozen (B.path i) hg)
  have hs' := hc.signs _ seven_zero hs
  have hh : B.early.card ≤ positive P A ρ := by
    apply le_trans _ (Nat.le_add_right _ _)
    apply fork_credit B ht hf (S:=Good P A ρ)
    intro i hi
    have hu := responsive_zero ht hf (mem_early.mp hi)
    exact low_path h hs' (B.path i) hu hu rfl
  exact hn.not_ge (hh.trans (hc.budget _ seven_zero))

theorem chosen_favored (ht : P.Trimmed f) (hf : Shows e (Negative g) f) (hg : g (ground r) = false)
    (he : B.early = selectors) (hl : B.Last l) :
    ∃ p, Favored l p ∧ 4 ≤ signed P (cofactor e g hg p) := by
  by_contra! hn
  have hc : Clean P e (Negative g) l := by
    intro p hp
    have hm := B.many ht hf
    have hu : B.early.card ≤ ∑ x ∈ coldSet (cofactor e g hg p) P, P.excess x :=
      fork_credit B ht hf (fun i hi => frozen_favored ht hf he hl (he ▸ hi) hp)
    have hh := hn p hp
    unfold signed at hh
    have hv : losses (cofactor e g hg p) P = 0 := by omega
    intro z hz x hx y hy hf' hu'
    exact lossless hv hz hx hy hf' hu'
  have hu := (favored_excess ht hf hl.1).trans
    (sum_le_sum_of_subset (f:=P.excess) (isolated hg hc))
  have := hn _ (favored_zero l)
  unfold signed at this
  omega

theorem all_tidy (h : UsesBlock P A e) (ht : P.Trimmed f) (hf : Shows e (Negative g) f)
    (hc : Tight P A e hg) (he : B.early = selectors) (hl : B.Last l) :
    Tidy P A e hg l := by
  obtain ⟨q,hq,hq'⟩ := chosen_favored ht hf hg he hl
  have hs := hc.signs q hq.1 hq'
  suffices hh : ∀ m, ∀ p, (onBits p).card = m → Favored l p →
      noWaste P A (cofactor e g hg p) from fun p hp => hh _ p rfl hp
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro p hm hp
    apply clean (hc.budget _ hp.1)
    apply (B.many ht hf).trans
    apply fork_credit B ht hf (S:=Good P A (cofactor e g hg p))
    intro i hi
    have hi' : i ∈ selectors := he ▸ hi
    have hu := responsive_favored ht hf he hl hi' hq
    have hv := responsive_favored ht hf he hl hi' hp
    cases hh : p i with
    | false => exact low_path h hs (B.path i) hu hv hh
    | true =>
      have ho := favored_clear hp i
      have hj := (clear_decreases hh).trans_eq hm
      exact high_path h hs (B.path i) hu hv (responsive_favored ht hf he hl hi' ho) hh
        (ih _ hj _ rfl ho)

theorem impossible (h : UsesBlock P A e) (ht : P.Trimmed f) (hf : Shows e (Negative g) f)
    (hc : Tight P A e hg) : False := by
  obtain ⟨B⟩ := first_exists hf ht
  obtain ⟨l,hl⟩ := B.last_exists
  have he := selectors_forced h ht hf hc B
  have hv := tidy_excess ht hf hl.1 (all_tidy h ht hf hc he hl)
  have hh := hc.budget (ground 7) seven_zero
  unfold positive at hh
  omega

end QGCT.Gap.PairTests.Isolation.ExactOr
