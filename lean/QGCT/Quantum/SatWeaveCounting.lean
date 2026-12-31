module

public import QGCT.Quantum.SatWeaveMeasure

/-!
# A combiner bound for arbitrary collections of shared signals
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatWeave

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL
open QGCT.BooleanSemantics
open QGCT.Quantum.SatFlow

open scoped Classical

variable {b c d a z p m n L k : ℕ}

open Cslib.BitString Cslib.ForMathlib.Fin
open scoped BigOperators

variable {s : ℕ} {H : Finset (BooleanFunction b)}

def factors (f : BooleanFunction b) (Φ : BooleanFunction k) :=
  ∃ g : Fin k → BooleanFunction b,
    (∀ x, Φ (fun i => g i x) = f x) ∧ ∑ i, (b+1)^degree (g i) ≤ 4*k

lemma factor_count (Φ : BooleanFunction k) :
    (univ.filter (fun f : BooleanFunction b => factors f Φ)).card < 2^(12*k+1) := by
  rw [show 12*k+1 = 3*(4*k)+1 by ring]
  refine lt_of_le_of_lt (card_le_card ?_)
    (card_filter_macroTree_degree_le_lt (b:=b) (R:=4*k) Φ)
  intro u hu
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2⟩

lemma factors_of_signals (w : Width b m s) (h : BooleanFunction b)
    (Φ : BooleanFunction k) (v : Fin k → Signal (Domain b m))
    (hs : ∀ i, formulaSize (v i ∘ fix h) ≤ 2*s)
    (he : ∀ u, Φ (fun i => v i u) = andreev b m u) : factors h Φ := by
  obtain ⟨t,z,hd⟩ := w.simultaneous (fun i => v i ∘ fix h) hs
  refine ⟨fun i => (v i ∘ fix h) ∘ blockEmbed t z,?_,hd⟩
  exact fun x => (he _).trans (andreev_append_blockEmbed h t z x)

lemma Knows.factor {Ω : Type} {A : Finset (Signal Ω)} {f : Signal Ω} (h : Knows A f) :
    ∃ (v : Fin A.card → Signal Ω) (Φ : BooleanFunction A.card),
      (∀ i, v i ∈ A) ∧ (∀ x, Φ (fun i => v i x) = f x) := by
  let g : ↥A ≃ Fin A.card := Fintype.equivFinOfCardEq (Fintype.card_coe A)
  let v (i : Fin A.card) := (g.symm i).val
  let Φ : BooleanFunction A.card := fun u => decide (∃ y, (∀ i, v i y = u i) ∧ f y = true)
  refine ⟨v,Φ,fun i => (g.symm i).property,?_⟩
  intro x
  unfold Φ
  rw [Bool.eq_iff_iff,decide_eq_true_iff]
  constructor
  · rintro ⟨y,hy,he⟩
    refine (h _ _ ?_).trans he
    intro w hw
    have hi := (hy (g ⟨w,hw⟩)).symm
    simpa [v] using hi
  exact fun hf => ⟨x,fun _ => rfl,hf⟩

/-- A fixed combiner may be arbitrary and reuse all inputs. Each
observed bit may have a different small optimal formula at each table.
The count bounds how many tables can simultaneously have this property. -/
theorem signal_count (w : Width b m s) {A : Finset (Signal (Domain b m))}
    (hs : ∀ v ∈ A, (measure m H).price v ≤ 2*s) (he : Knows A (andreev b m)) :
    H.card < 2^(12*A.card+1) := by
  obtain ⟨v,Φ,hv,hΦ⟩ := he.factor
  refine lt_of_le_of_lt (card_le_card ?_) (factor_count (b:=b) Φ)
  intro t ht
  exact mem_filter.mpr ⟨mem_univ _,factors_of_signals w t Φ v
    (fun i => conditioned_le.mp (hs _ (hv i)) t ht) hΦ⟩

theorem signals_needed (w : Width b m s) {A : Finset (Signal (Domain b m))}
    (hs : ∀ v ∈ A, (measure m H).price v ≤ 2*s) (he : Knows A (andreev b m))
    (hk : 2^k ≤ H.card) : k ≤ 12*A.card := by
  have hi := Nat.lt_of_le_of_lt hk (signal_count w hs he)
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hi)

end QGCT.Quantum.SatWeave
