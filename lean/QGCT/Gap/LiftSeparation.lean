module

public import QGCT.Gap.LiftPair

/-!
# An exponential two-row period does not predict unrestricted complexity

For every length m ≥ 96 one and the same two-row equivalence class
has a quadratic-cost representative and at least 2^(2^floor(m/2)-1)
more expensive functions. All use every bit and all have a two-row
period exceeding 2^floor((m+3)/72). The expensive side is certified
simultaneously by one unrestricted price and by shared DAG counting.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Lift

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open FourCube Colors

variable {n k m a b : ℕ} {f : BooleanFunction (n+1)}

structure Family (m : ℕ) where
  numerator : ℕ
  denominator : ℕ
  period : 2^((m+3)/72) < numerator
  cheap : BooleanFunction m
  cheap_period : Period cheap numerator denominator
  cheap_cost : poolCost {cheap} ≤ 5*(m+1)^2 + 15
  price : SubmodPrice m (Balance.budget (m/2))
  expensive : Finset (BooleanFunction m)
  size : 2^(2^(m/2)-1) ≤ expensive.card
  shares : ∀ h ∈ expensive, Nonempty (Mutual cheap h)
  periods : ∀ h ∈ expensive, Period h numerator denominator
  lower : ∀ h ∈ expensive, Lower (m/2) h
  common : ∀ h ∈ expensive, 2^(m/2/3)*Balance.budget (m/2) ≤ price.value {h}
  strict : ∀ h ∈ expensive, Separated cheap h

theorem family_of_stage (hm : 96 ≤ width n k) (he : width n k / 2 = k)
    (ha : 2^((width n k+3)/72) < a) (hf : Period f a b)
    (hc : poolCost {f} ≤ 5*(n+2)^2+15) : Nonempty (Family (width n k)) := by
  have hk : 48 ≤ k := by omega
  obtain ⟨q,T,ht,hu⟩ := many_hard hf.uses hk
  obtain ⟨hg,⟨u⟩⟩ := simple_member hf.uses (show 2 ≤ k by omega)
  have hs := simple_quadratic hk hc
  have hp : ∀ h ∈ T, Nonempty (Mutual (simple f k) h) := by
    intro h hh
    obtain ⟨v⟩ := (hu h hh).1.2
    exact ⟨u.symm.trans v⟩
  have hq : ∀ h ∈ T, Period h a b := by
    intro h hh
    obtain ⟨⟨hh',⟨v⟩⟩,_⟩ := hu h hh
    exact hf.transfer hh' v
  let q' : SubmodPrice (width n k) (Balance.budget (width n k / 2)) := he.symm ▸ q
  have ht' : 2^(2^(width n k/2)-1) ≤ T.card := by rw [he]; exact ht
  have hl : ∀ h ∈ T, Lower (width n k/2) h := by rw [he]; exact fun h hh => (hu h hh).2.1
  refine ⟨a,b,ha,simple f k,hf.transfer hg u,hs,q',T,ht',hp,hq,hl,?_,
    fun h hh => separated hm hs (hl h hh)⟩
  intro h hh
  have aux {j : ℕ} (e : k = j) :
      2^(j/3)*Balance.budget j ≤ (show SubmodPrice (width n k) (Balance.budget j) from
        e ▸ q).value {h} := by
    subst j
    exact (hu h hh).2.2
  exact aux he.symm

theorem separation (hm : 96 ≤ m) : Nonempty (Family m) := by
  obtain ⟨n,he,hn⟩ := split_arity hm
  obtain ⟨f,a,b,h,hf,hc⟩ := exponential_cost (by omega : 9 ≤ n+1)
  rw [← he]
  exact family_of_stage (by omega) (by omega)
    (lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) h) hf hc


end QGCT.Gap.Slices.Lift
