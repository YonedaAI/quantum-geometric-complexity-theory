module

public import QGCT.Masking.NoiseRange

/-!
# All orders and all nonnegative TV tolerances

There is no growth restriction on the observed order. In total
variation the exact condition adds the requirement ε<1 eventually.
For sign entries the same precision and order characterization holds
through normalized error 1 inclusive.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Filter QGCT.Moments QGCT.Voting

namespace Noise

variable {n R : ℕ} {e : ℕ → ℝ} {P : (n : ℕ) → BooleanFunction n → BooleanFunction n → Prop}

theorem tv_le_one (f g : BooleanFunction n) (S : Finset (BitString n)) : tv f g S ≤ 1 := by
  have he : variation (translates f) (translates g) S ≤ 2 * (2:ℤ)^n := by
    have hh : ∀ a : BitString n, a ∉ univ → ∀ x ∈ S,
        translates f a x = translates g ((Equiv.refl _) a) x := by simp
    simpa [BitString] using coupling (Equiv.refl _) univ hh
  rw [tv,div_le_one (by positivity : (0:ℝ) < 2*2^n)]
  exact_mod_cast he

theorem Transfer.nontrivial (h : Transfer R P batchSize)
    (hr : ∀ᶠ n in atTop, P n (emptyTable n) (emptyTable n)) :
    ∀ᶠ n in atTop, ¬ ∀ f, P n f (emptyTable n) := by
  classical
  choose F _ hc using fun n => ball_price (emptyTable n) (le_refl (2^n))
  let U : Tables := fun n => if P n (F n) (emptyTable n) then F n else emptyTable n
  have hh : PolynomiallyBounded (fun n => batchSize (U n)) := by
    apply h U emptyTable
    filter_upwards [hr] with n hn
    refine ⟨Low.empty _,?_⟩
    unfold U
    split
    · assumption
    exact hn
  obtain ⟨j,hj⟩ := classExponent_poly hh
  filter_upwards [hj,power_domination j] with n hn he
  intro hp
  have hu : U n = F n := ite_eq_left (hp _)
  rw [hu] at hn
  exact he.not_ge ((hc n).trans hn)

theorem tv_nontrivial {D : ℕ → ℕ} (he : ∀ᶠ n in atTop, 0 ≤ e n)
    (h : Transfer R (fun n f g => TVClose f g (D n) (e n)) batchSize) :
    ∀ᶠ n in atTop, e n < 1 := by
  have hr : ∀ᶠ n in atTop, TVClose (emptyTable n) (emptyTable n) (D n) (e n) := by
    filter_upwards [he] with n hn
    intro S hs
    exact (Agreement.zero (f := emptyTable n) (g := emptyTable n) (d := D n)
      (fun _ _ _ => rfl) _ hs).trans hn
  filter_upwards [h.nontrivial hr] with n hn
  exact lt_of_not_ge fun hc => hn (fun f S _ => (tv_le_one f _ S).trans hc)

theorem InRange.tv (D : ℕ → ℕ) (he : ∀ᶠ n in atTop, e n < 1) :
    InRange (fun n f g => TVClose f g (D n) (e n)) (fun n => D n/2) := by
  filter_upwards [he] with n hn
  intro f g h
  exact Or.inl (fun m hm => (TVClose.common h hn) _ (hm.trans (Nat.mul_div_le _ _)))

theorem InRange.entry (D : ℕ → ℕ) (he : ∀ᶠ n in atTop, e n ≤ 1) :
    InRange (fun n f g => EntryClose f g (D n) (e n)) (fun n => D n/2) := by
  filter_upwards [he] with n hn
  intro f g h
  exact Or.inr (fun xs => (h _ (Nat.mul_div_le _ _) xs).trans hn)

theorem InRange.single (D : ℕ → ℕ) (he : ∀ᶠ n in atTop, e n ≤ 1) :
    InRange (fun n f g => SingleClose f g (D n) (e n)) (fun n => effective (D n)) := by
  filter_upwards [he] with n hn
  intro f g h
  apply Or.inr
  unfold effective
  split
  · rename_i hd
    have hh (m : ℕ) (hm : m = D n) (xs : Fin m → BitString n) :
        |moment f xs - moment g xs| / 2^n ≤ 1 := by
      subst m
      exact (h _).trans hn
    intro xs
    exact hh _ (by obtain ⟨u,hu⟩ := hd;omega) xs
  intro xs
  simp [moment]

theorem tv_unrestricted (hR : 0 < R) (D : ℕ → ℕ) (he : ∀ᶠ n in atTop, 0 ≤ e n) :
    Classification R (fun n f g => TVClose f g (D n) (e n))
      ((∀ᶠ n in atTop, e n < 1) ∧ Threshold R D e) := by
  let Q := fun n f g => TVClose (n := n) f g (D n) (e n)
  have main (hu : ∀ᶠ n in atTop, e n < 1) : Classification R Q (Threshold R D e) := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hR.ne'
    rw [← half_threshold]
    exact (Measures.tv D he).unit_iff (InRange.tv D hu)
      (he.and (hu.mono fun _ h => h.le)) r
  have nec (h : Transfer R Q batchSize) := tv_nontrivial he h
  have pr : TopRecovery R Q → Transfer R Q size := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hR.ne'
    exact DegreeRepair.size
  have ps : Transfer R Q size → Transfer R Q batchSize :=
    fun h F G hf => batch_poly_of_size (h F G hf)
  exact ⟨⟨fun h => ⟨nec (ps (pr h)),(main (nec (ps (pr h)))).1.mp h⟩,
      fun h => (main h.1).1.mpr h.2⟩,
    ⟨fun h => ⟨nec (ps h),(main (nec (ps h))).2.1.mp h⟩,
      fun h => (main h.1).2.1.mpr h.2⟩,
    ⟨fun h => ⟨nec h,(main (nec h)).2.2.mp h⟩,fun h => (main h.1).2.2.mpr h.2⟩⟩

theorem entry_unit (hR : 0 < R) (D : ℕ → ℕ) (he : ∀ᶠ n in atTop, 0 ≤ e n ∧ e n ≤ 1) :
    Classification R (fun n f g => EntryClose f g (D n) (e n)) (Threshold R D e) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hR.ne'
  rw [← half_threshold]
  exact (Measures.entries D (he.mono fun _ h => h.1)).unit_iff
    (InRange.entry D (he.mono fun _ h => h.2)) he r

theorem single_unit (hR : 0 < R) (D : ℕ → ℕ) (he : ∀ᶠ n in atTop, 0 ≤ e n ∧ e n ≤ 1) :
    Classification R (fun n f g => SingleClose f g (D n) (e n))
      ((∀ᶠ n in atTop, Even (D n)) ∧ Threshold R D e) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hR.ne'
  rw [← effective_threshold]
  exact (Measures.single D (he.mono fun _ h => h.1)).unit_iff
    (InRange.single D (he.mono fun _ h => h.2)) he r

end Noise

end QGCT.Masking
