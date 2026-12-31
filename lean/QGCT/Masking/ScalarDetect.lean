module

public import QGCT.Masking.ScalarParity

/-!
# A differing tensor entry forces an unsigned subset query

Induct on the set of positions with odd multiplicity. In the expansion
of the unsigned response on that set, the terms with smaller odd support
agree by induction. All other terms have the same moment, and at least
one reproduces the original difference.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Positions.Scalar

variable {n t : ℕ} {f g : BooleanFunction n} {U V : Pool n}

theorem strict_query {xs : Fin (2*t) → BitString n} (hs : oddSet xs = V) (hv : V.Nonempty)
    (hlt : moment f xs < moment g xs)
    (hi : ∀ ys : Fin (2*t) → BitString n, oddSet ys ⊂ V → moment f ys = moment g ys) :
    value (distinct V) t f < value (distinct V) t g := by
  rw [distinct_expansion,distinct_expansion]
  apply sum_lt_sum
  · intro p _
    let ys := enumerate V ∘ p
    have hy : oddSet ys ⊆ V := by
      intro y hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp (oddSet_subset _ hy)
      exact (V.equivFin.symm (p i)).property
    rcases eq_or_ssubset_of_subset hy with he|he
    · rw [moment_oddSet,moment_oddSet,show oddSet (enumerate V ∘ p) = V from he,← hs,
        ← moment_oddSet,← moment_oddSet]
      exact hlt.le
    exact (hi ys he).le
  obtain ⟨p,hp⟩ := redirected xs hs.le hv
  exact ⟨p,mem_univ _,by rw [hp,hp];exact hlt⟩

theorem subset_recovers (h : ∀ V ⊆ U, value (distinct V) t f = value (distinct V) t g)
    (xs : Fin (2*t) → BitString n) (hs : oddSet xs ⊆ U) : moment f xs = moment g xs := by
  suffices ∀ V ⊆ U, ∀ ys : Fin (2*t) → BitString n, oddSet ys = V →
      moment f ys = moment g ys from this _ hs xs rfl
  intro V
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    intro hv ys he
    rcases V.eq_empty_or_nonempty with hV|hV
    · rw [moment_oddSet,moment_oddSet,he,hV]
      simp [productMoment]
    have hh (zs : Fin (2*t) → BitString n) (hz : oddSet zs ⊂ V) :
        moment f zs = moment g zs := ih _ hz (hz.1.trans hv) _ rfl
    rcases lt_trichotomy (moment f ys) (moment g ys) with hl|hl|hl
    · exact ((strict_query he hV hl hh).ne (h V hv)).elim
    · exact hl
    exact ((strict_query he hV hl (fun z hz => (hh z hz).symm)).ne (h V hv).symm).elim

theorem subset_iff (U : Pool n) (t : ℕ) (f g : BooleanFunction n) :
    (∀ V ⊆ U, value (distinct V) t f = value (distinct V) t g) ↔
      ∀ xs : Fin (2*t) → BitString n, (∀ i, xs i ∈ U) → moment f xs = moment g xs := by
  constructor
  · intro h xs hx
    apply subset_recovers h xs
    intro x hs
    obtain ⟨i,_,rfl⟩ := mem_image.mp (oddSet_subset _ hs)
    exact hx _
  intro h V hv
  rw [distinct_expansion,distinct_expansion]
  exact sum_congr rfl fun p _ => h _ (fun i => hv (V.equivFin.symm (p i)).property)

end Positions.Scalar

end QGCT.Masking
