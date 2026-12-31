module

public import QGCT.Masking.QueryCycleSquare

/-!
# Joint arithmetic transfer at all positive powers including the boundary

Any visible even order reaching the squared resolution suffices.
The witnessing place and cycle count can vary with the width.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Langlands QGCT.Langlands.Arithmetic FiniteField Filter
open scoped Classical

namespace Coherent.Mixed

variable {U : Schedule} {b : ℝ}

theorem square (hb : 0 < b) (hu : Cycles.Square (admitted U b)) : Cycles.Both (Reads U b) := by
  obtain ⟨j,_,he⟩ := cutoff b
  have hh : admitted U b = Uses U j := by
    ext n d
    exact exists_congr fun c => and_congr_right fun _ => and_congr_right fun h => (he c h).symm
  rw [hh] at hu
  obtain ⟨r,hr,hm⟩ := hu
  let A := fun n t => r n ^ 2 ≤ t ∧ 2*t ∈ Uses U j n
  let s := fun n => if h : ∃ t, A n t then h.choose else 0
  have hs : ∀ᶠ n in atTop, A n (s n) := by
    filter_upwards [hm] with n hn
    have hp : ∃ t, A n t := hn
    rw [show s n = hp.choose by simp [s,hp]]
    exact hp.choose_spec
  apply glue hb (hs.mono fun _ h => h.2)
  intro c hp hl
  exact Cycles.square hp hb ((he c hp).mp hl)
    ⟨r,hr,hs.mono fun n h => ⟨s n,h.1,rfl⟩⟩

variable {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {m : ℕ} [NeZero m] {H : Subgroup (Gal(Extension K p m / K))}
    [Fintype (Gal(Extension K p m / K) ⧸ H)] [DecidableEq (Gal(Extension K p m / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s t : CosetSection H) (W : ℕ → ℕ → Set (Place K))

theorem arithmetic_square (hb : 0 < b) (hu : Cycles.Square (visible H W b)) :
    Cycles.Both (places h s t W b) := by
  rw [places_eq h s t W hb]
  rw [visible_eq] at hu
  exact square hb hu

end Coherent.Mixed

end QGCT.Masking
