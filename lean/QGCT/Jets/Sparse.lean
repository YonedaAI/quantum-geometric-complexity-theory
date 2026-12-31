module

public import QGCT.Jets.Asymptotic

/-!
# Every infinite observation schedule detects the full law
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology Classical

namespace QGCT.Jets

open MvPolynomial Real
namespace Law

variable {p g : ℕ → ℝ} (h : Law p g) (hp : ∀ k, 0 < p k)

include h hp

theorem nonzero {q : MvPolynomial ℕ ℝ} (hq : q ≠ 0) :
    aeval (heat p g) q ≠ 0 :=
  fun he => hq ((algebraicIndependent_iff.mp (h.independent hp)) _ he)

theorem leading {q : MvPolynomial ℕ ℝ} (hq : q ≠ 0) :
    ∃ t c : ℝ, c ≠ 0 ∧ Tendsto (fun m => eval (frame p g m) q * exp t^m) atTop (𝓝 c) := by
  unfold frame
  simpa only [at_point] using (Series.poly h.series q).leading (h.nonzero hp hq)

theorem eventual_sign {q : MvPolynomial ℕ ℝ} (hq : q ≠ 0) :
    (∀ᶠ m in atTop, 0 < eval (frame p g m) q) ∨
      (∀ᶠ m in atTop, eval (frame p g m) q < 0) := by
  unfold frame
  simpa only [at_point] using (Series.poly h.series q).sign (h.nonzero hp hq)

theorem sparse {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    AlgebraicIndependent ℝ (fun r i => heat p g r (m i)) := by
  rw [algebraicIndependent_iff]
  intro q hq
  by_contra hn
  have he : ∀ᶠ n in atTop, eval (frame p g n) q ≠ 0 := by
    rcases h.eventual_sign hp hn with hu|hu
    · exact hu.mono fun _ hh => hh.ne'
    exact hu.mono fun _ hh => hh.ne
  obtain ⟨i,hi⟩ := (hm.eventually he).exists
  exact hi ((at_point (fun r i => heat p g r (m i)) q i).symm.trans (congrFun hq i))

end Law

end QGCT.Jets
