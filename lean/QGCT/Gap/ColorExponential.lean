module

public import QGCT.Gap.ColorPeriod

/-!
# An exponential least batch period for a single self-dual output

For every n ≥ 9 there is an essential n-bit function of decrease
four and ordinary two-row cost three whose least attaining batch
size and least optimal integer gate budget both exceed 2^((n+3)/24)
with the exponent rounded down. No reserve improves finite costs.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Colors

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m a b : ℕ} {f : BooleanFunction n}

def ReserveSafe (f : BooleanFunction n) : Prop :=
  ∀ {N c : ℕ} {Z : Multiset (Pool n)},
    Run (invariantRules n 2) (Z+N • {∅}) (Z+N • {{f}}) c →
      invariantCost 2 {f} N ≤ c

structure Period (f : BooleanFunction n) (a b : ℕ) : Prop where
  dual : SelfDual f
  uses : FourCube.UsesEveryBit f
  height : decrease (panel {f}) = 4
  ordinary : profileCost 2 {f} = 3
  positive : 0 < b
  order : b ≤ a
  reduced : Nat.Coprime a b
  rate : invariantRate 2 {f} = 3-b/(a:ℝ)
  batches : ∀ N, ((invariantCost 2 {f} N:ℝ) = N*invariantRate 2 {f} ↔ a ∣ N)
  budgets : ∀ j, 0 < j → ((∃ p : SubmodPrice n j, AttainsProfile 2 {f} p) ↔ a ∣ j)
  reserve : ReserveSafe f

theorem ReserveSafe.transfer (hf : ReserveSafe f) {g : BooleanFunction m} (u : Mutual f g) :
    ReserveSafe g := by
  intro N c Z h
  have hh := u.right.free.run h
  have hz : substitute u.right.map ∅ = ∅ := Set.image_empty _
  have hs : substitute u.right.map {g} = {f} := by
    simp only [substitute,Set.image_singleton,u.second]
  simp only [Multiset.map_add,Multiset.map_nsmul,Multiset.map_singleton,hz,hs] at hh
  rw [u.batch]
  exact hf hh

theorem Period.expand (h : Period f a b) (hn : 2 ≤ n) (hm : n ≤ m) :
    ∃ g : BooleanFunction m, Period g a b := by
  obtain ⟨g,hg,⟨u⟩⟩ := Inflation.extension hn hm h.uses
  exact ⟨g,u.selfdual h.dual,hg,u.height.trans h.height,u.ordinary.trans h.ordinary,
    h.positive,h.order,h.reduced,u.rate.trans h.rate,
    fun N => by rw [u.batch,u.rate,h.batches],
    fun j hj => (u.budgets j).trans (h.budgets j hj),ReserveSafe.transfer h.reserve u⟩

namespace Myc

attribute [local instance] Stage.finite

variable {t : ℕ} (s : Stage t)

theorem Stage.period : Period s.M.target s.a s.b := by
  obtain ⟨u,v,h⟩ := s.edge_exists
  have : Nonempty s.V := ⟨u⟩
  exact ⟨s.M.target_dual,s.M.essential s.covered h,s.M.height h,s.M.ordinary h,
    s.R.positive,s.R.order,s.R.reduced,s.M.rate s.R,s.M.period s.R,
    fun _ => s.M.budgets s.R,s.M.reserve⟩

theorem Stage.arity : Colors.arity s.V s.V + 3 = 12*2^t := by
  rw [arity_eq]
  have := s.size
  omega

theorem stage_period (t n : ℕ) (hn : 12*2^t ≤ n+3) :
    ∃ (f : BooleanFunction n) (a b : ℕ), 2^(2^t) ≤ a ∧ Period f a b := by
  let s := stage t
  have hh := s.arity
  have := Nat.two_pow_pos t
  obtain ⟨f,hf⟩ := s.period.expand (by omega) (show arity s.V s.V ≤ n by omega)
  exact ⟨f,s.a,s.b,s.large,hf⟩

end Myc

theorem exponential (hn : 9 ≤ n) :
    ∃ (f : BooleanFunction n) (a b : ℕ), 2^((n+3)/24) < a ∧ Period f a b := by
  let t := Nat.log 2 ((n+3)/12)
  have hl : 2^t ≤ (n+3)/12 := Nat.pow_log_le_self 2 (by omega)
  have hu : (n+3)/12 < 2^(t+1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ] at hu
  obtain ⟨f,a,b,h,hf⟩ := Myc.stage_period t n (by omega)
  exact ⟨f,a,b,lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (by omega)) h,hf⟩

end QGCT.Gap.Slices.Colors
