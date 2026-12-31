module

public import QGCT.Gap.BackgroundTriples
public import QGCT.Gap.TourDecreasing

/-!
# The sharp arity threshold for antitone pools

Arity at most two allows an optimal integral price of
gate budget one. At arity three the least exact batch size
and least exact integer price budget can both be exponential,
even for linearly many outputs.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Polarity

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {A F G : Family n} {T : Triple n} {D : Pair n} {w : Triple n → ℕ}

open Library.Background (relative relative_le relative_spec)
open Library.Background.Polarity Slices.Cut
variable {I J : Finset (Fin n)} {R : ℕ}

open Library.Tournament (negwire sources)
open Library.Tournament.Decreasing (support_neg)
open Slices.Support (support Uses mem_support)

def inverse (T : Triple n) : BooleanFunction n := target T ∘ flip univ

def decreasing (F : Family n) : Pool n := signed univ univ (outputs F)

theorem inverse_iff (T : Triple n) (x : BitString n) :
    inverse T x = true ↔ ∃ i ∈ T.val, x i = false := by
  simp [inverse,Library.Background.Polarity.flip,target,clause]

theorem inverse_anti (T : Triple n) : Antitone (inverse T) := by
  intro x y he
  apply Bool.le_iff_imp.mpr
  intro hy
  obtain ⟨i,hi,hv⟩ := (inverse_iff _ _).mp hy
  exact (inverse_iff _ _).mpr ⟨i,hi,le_bot_iff.mp ((he i).trans_eq hv)⟩

theorem inverse_support (T : Triple n) : support (inverse T) = T.val := by
  ext i
  rw [mem_support]
  constructor
  · rintro ⟨x,hx⟩
    by_contra hi
    apply hx
    apply Bool.eq_iff_iff.mpr
    rw [inverse_iff,inverse_iff]
    exact exists_congr fun j => and_congr_right fun hj =>
      by rw [Function.update_of_ne (by rintro rfl; contradiction)]
  intro hi
  refine ⟨fun _ => true,?_⟩
  have hl : inverse T (fun _ => true) ≠ true := by simp [inverse_iff]
  exact fun he => hl (he.symm.trans ((inverse_iff _ _).mpr ⟨i,hi,by simp⟩))

theorem inverse_injective (n : ℕ) : Function.Injective (inverse (n:=n)) :=
  fun T U h => Subtype.ext (by rw [← inverse_support T,h,inverse_support])

theorem decreasing_eq (F : Family n) :
    decreasing F = sources univ ∪ inverse '' (F : Set (Triple n)) := by
  change sources univ ∪ (fun f => f ∘ flip univ) '' (target '' (F : Set (Triple n))) = _
  rw [Set.image_image]
  rfl

theorem decreasing_card (F : Family n) : Nat.card (decreasing F) = n + F.card := by
  have hd : Disjoint (sources univ) (inverse '' (F : Set (Triple n))) := by
    rw [Set.disjoint_left]
    rintro _ hf ⟨T,_,rfl⟩
    obtain ⟨i,_,he⟩ := source_iff.mp hf
    have ht := T.property
    rw [← inverse_support T,he,support_neg,card_singleton] at ht
    contradiction
  rw [decreasing_eq,Nat.card_coe_set_eq,Set.ncard_union_eq hd,Set.ncard_image_of_injective _
    (inverse_injective n),Set.ncard_coe_finset,← Nat.card_coe_set_eq,source_card,
    card_univ,Fintype.card_fin]

theorem decreasing_members (F : Family n) (f : BooleanFunction n) (hf : f ∈ decreasing F) :
    Antitone f ∧ ((support f).card = 1 ∨ (support f).card = 3) := by
  rw [decreasing_eq] at hf
  rcases hf with hf|⟨T,_,rfl⟩
  · obtain ⟨i,_,rfl⟩ := source_iff.mp hf
    refine ⟨?_,.inl (by rw [support_neg,card_singleton])⟩
    intro x y he
    apply Bool.le_iff_imp.mpr
    simp only [negwire,Bool.not_eq_true']
    exact fun hy => le_bot_iff.mp ((he i).trans_eq hy)
  exact ⟨inverse_anti T,.inr (by rw [inverse_support,T.property])⟩

theorem decreasing_shift (F : Family n) : Shift (outputs F) (decreasing F) n := by
  simpa only [card_univ,Fintype.card_fin,decreasing] using shift (subset_refl univ) F

theorem exponential (k : ℕ) :
    ∃ S : Pool (2*k+2), Nat.card S = 5*k+2 ∧
      (∀ f ∈ S, Antitone f ∧ ((support f).card = 1 ∨ (support f).card = 3)) ∧
      poolCost S = 6*k + 2 + (k+1)/2 ∧
      (∀ R N, reserveCost S R N = ladderCost k N + N*(2*k+2)) ∧
      (∀ N : ℕ, (batchCost S N:ℝ) = N*maximumPrice S ↔ 2^k ∣ N) ∧
      ∀ b : ℕ, 0 < b → ((∃ p : SubmodPrice (2*k+2) b, (p.value S:ℝ)/b = maximumPrice S) ↔
        2^k ∣ b) := by
  obtain ⟨F,_,_,_,h,_,_,_⟩ := ladder_exists k (2*k+2) le_rfl
  have hs := decreasing_shift F
  refine ⟨decreasing F,?_,decreasing_members F,?_,?_,?_,?_⟩
  · rw [decreasing_card,h.card]
    omega
  · rw [hs.ordinary,h.cost]
    omega
  · intro R N
    rw [hs.reserve,reserve_original,h.batch]
  · intro N
    exact (hs.period _).trans (h.period N)
  exact fun b hb => (hs.budgets hb).trans (h.budget_iff hb)

end QGCT.Gap.Cover.Polarity
