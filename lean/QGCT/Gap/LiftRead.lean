module

public import QGCT.Gap.LiftLargePeriod

/-!
# One price reads all transferred functions simultaneously

Fix a literal restriction of the outer function. The associated
decoder is independent of the inner truth table. Its cost is shared
across all coordinates of the decoder, including both constants.
A single pulled-back price of the same budget works for every word.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Lift

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Voting FourCube

variable {n k b : ℕ} {f : BooleanFunction (n+1)}

def read (x : BitString n) (k : ℕ) (z : BitString k) : BitString (width n k) :=
  Fin.append x (decoder k (bits k) z)

theorem decoder_constants (k r : ℕ) : constants k ⊆ coordinates (decoder k r) := by
  rintro _ ⟨a,rfl⟩
  cases a
  · exact ⟨Fin.natAdd k (Fin.natAdd r (1 : Fin 3)),funext fun z => by simp [decoder,pack]⟩
  exact ⟨Fin.natAdd k (Fin.natAdd r (0 : Fin 3)),funext fun z => by simp [decoder,pack]⟩

theorem read_cost (x : BitString n) (k : ℕ) : poolCost (coordinates (read x k)) ≤ 10*k+12 := by
  apply le_trans _ (decoder_cost k (bits k))
  apply cost_mono
  rintro _ ⟨i,rfl⟩
  induction i using Fin.addCases with
  | left i =>
    exact decoder_constants _ _ ⟨x i,funext fun z => by simp [read]⟩
  | right i => exact ⟨i,funext fun z => by simp [read]⟩

theorem read_all (hf : UsesEveryBit f) (k : ℕ) :
    ∃ (x : BitString n) (a : Bool), ∀ g : BooleanFunction k,
      transfer f g ∘ read x k = (fun z => g z ^^ a) := by
  obtain ⟨x,a,hx⟩ := literal hf
  refine ⟨x,a,?_⟩
  intro g
  funext z
  change graft f (embed (bits k) g) (Fin.append x (decoder k (bits k) z)) = _
  rw [graft_append,hx]
  rw [show embed _ g _ = g z from congrFun (decode (bits_enough k) g) z]

theorem lift_price (hf : UsesEveryBit f) (p : SubmodPrice k b) :
    ∃ q : SubmodPrice (width n k) b, ∀ g : BooleanFunction k,
      p.value {g} ≤ q.value {transfer f g} + (10*k+13)*b := by
  obtain ⟨x,a,hx⟩ := read_all hf k
  refine ⟨pullback p (read x k),?_⟩
  intro g
  have h₁ := pullback_singleton p (read x k) (transfer f g)
  have h₂ := complement_units p (transfer f g ∘ read x k) a
  have he : (fun z => (transfer f g ∘ read x k) z ^^ a) = g := by
    rw [hx]
    cases a <;> simp
  rw [he] at h₂
  have h₃ : p.value (coordinates (read x k)) ≤ (10*k+12)*b :=
    (p.value_le _).trans (Nat.mul_le_mul_right b (read_cost x k))
  linarith only [h₁,h₂,h₃]

theorem lift_near_sqrt (hf : UsesEveryBit f) (hk : 10 ≤ k) :
    ∃ q : SubmodPrice (width n k) (Balance.budget k),
    (univ.filter fun g : BooleanFunction k =>
      4*(q.value {transfer f g} + (10*k+13)*Balance.budget k) <
        Balance.width k * Balance.budget k).card ≤ k + 2^(2^k / 2) := by
  obtain ⟨p,hp⟩ := Balance.near_sqrt hk
  obtain ⟨q,hq⟩ := lift_price hf p
  refine ⟨q,(card_le_card ?_).trans hp⟩
  intro g hg
  exact mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt (Nat.mul_le_mul_left _ (hq g)) (mem_filter.mp hg).2⟩


end QGCT.Gap.Slices.Lift
