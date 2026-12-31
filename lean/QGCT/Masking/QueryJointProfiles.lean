module

public import QGCT.Masking.QueryJointFinite

/-!
# Arithmetic places and independent physical constraints

One precise criterion accounts simultaneously for distinct noise
levels, supports, powers, orders and query budgets. A finite family
of such profiles can be combined by `Criterion.family`.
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


open QGCT.Langlands QGCT.Langlands.Arithmetic FiniteField

variable {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {m : ℕ} [NeZero m] {H : Subgroup (Gal(Extension K p m / K))}
    [Fintype (Gal(Extension K p m / K) ⧸ H)] [DecidableEq (Gal(Extension K p m / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s t : CosetSection H) (W : ℕ → ℕ → Set (Place K))
    {R P X Y : Schedule} {L B u v w e : ℝ} {Q : ℕ → ℕ}

theorem arithmetic (hb : 0 < b) (hw : Mixed.high_capped (Mixed.cycles H W) b) :
    Criterion (Mixed.visible H W b) (Mixed.places h s t W b) := by
  rw [Mixed.visible_eq]
  exact compatible (Mixed.local_tests h s t W hb hw) hb

theorem transcripts (hb : 0 < b) (hu : Mixed.PrefixSmall R b) (ht : Mixed.Probes R b T) :
    Criterion (Mixed.admitted (Mixed.down R) b) T :=
  compatible (ht.compatible hb hu) hb

theorem physical (hb : 0 < b) (hp : Mixed.PrefixSmall P b) (hl : 2 ≤ L) (he : 1 ≤ B) :
    Criterion (Mixed.admitted (Mixed.doubled P) b) (Mixed.coherent P (Mixed.physical L B) b) :=
  compatible (Mixed.physical_tests hb hp hl he) hb

theorem combined (hu : 0 < u) (hw : Mixed.high_capped (Mixed.cycles H W) u)
    (hv : 0 < v) (hR : Mixed.PrefixSmall R v) (ht : Mixed.Probes R v T)
    (hw' : 0 < w) (hP : Mixed.PrefixSmall P w) (hl : 2 ≤ L) (he : 1 ≤ B)
    (hq : Sparsify.Geometric Q a) (ha : 1 ≤ a) (hb : 2 ≤ b)
    (hX : Mixed.PrefixSmall X (Real.sqrt a*b))
    (he' : 2 ≤ e) (hY : ∀ n t, ∀ c ∈ Y n t, c ≤ j) :
    let data := pair (Mixed.places h s t W u) (pair T (pair (Mixed.coherent P (Mixed.physical L B) w)
      (pair (sparse X Q b) (full Y e))))
    let usable := union (Mixed.visible H W u) (union (Mixed.admitted (Mixed.down R) v)
      (union (Mixed.admitted (Mixed.doubled P) w)
        (union (Mixed.admitted (Mixed.doubled X) (Real.sqrt a*b)) (active Y))))
    (Magnitude.Preserves data size ↔ Enough usable) ∧
      (Magnitude.Preserves data batchSize ↔ Enough usable) :=
  ((arithmetic h s t W hu hw).combine ((transcripts hv hR ht).combine
    ((physical hw' hP hl he).combine ((supported hq ha hb hX).combine
      (unrestricted he' hY))))).sharp

end Coherent.Joint

end QGCT.Masking
