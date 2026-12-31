module

public import QGCT.Intersection.Universal

/-!
# Exact error threshold for normalized representations of all gate prices
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Module Finset

namespace QGCT.Intersection

variable {X I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {u v w : H}

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {n : ℕ} {δ : ℝ}

/-- This price is paid just when all wires are present. -/
def finalUnit (n : ℕ) : Price n where
  value S := if S = Set.univ then 1 else 0
  mono := by
    intro A B h
    by_cases ha : A = Set.univ
    · subst A
      simp [Set.eq_univ_of_univ_subset h]
    · simp [ha]
  free := by
    have he : (inputs n : Pool n) ≠ Set.univ := by
      intro e
      have hm : (fun _ : BitString n => false) ∈ inputs n := e.symm ▸ Set.mem_univ _
      obtain ⟨i,hi⟩ := hm
      have ht := congrFun hi (fun _ => true)
      exact (by decide : true ≠ false) ht
    simp [he]
  step _ _ _ _ := by split <;> omega

theorem final_rank (A : Pool n) (ha : A.Nonempty) : complement (finalUnit n).value A = 1 := by
  have he : Aᶜ ≠ Set.univ := by
    intro h
    obtain ⟨a,ha'⟩ := ha
    exact (show a ∈ Aᶜ from h.symm ▸ Set.mem_univ _) ha'
  simp [complement,finalUnit,he]

def coordinate (n : ℕ) : Fin n ↪ BooleanFunction n where
  toFun i := fun x => x i
  inj' := by
    intro i j h
    have he := congrFun h (fun k => decide (k = i))
    by_contra hn
    simp [Ne.symm hn] at he

/-- Exact rank normalization means that the empty event has rank zero. -/
def EveryPrice (d : ℝ) : Prop :=
  ∀ n (p : Price n), Possible (BooleanFunction n) (complement p.value) d

def ScaledPrices (d : ℝ) : Prop :=
  ∀ n (p : Price n), ∃ c : ℕ, 0 < c ∧
    Possible (BooleanFunction n) (fun A => complement p.value A * c) d

theorem from_ranks (h : EveryRank δ) : EveryPrice δ :=
  fun _ p => h _ _ (complement_mono p.mono)

theorem price_scales (h : EveryPrice δ) : ScaledPrices δ := by
  intro n p
  exact ⟨1,by decide, by simpa using h n p⟩

theorem price_necessary (h : ScaledPrices δ) : sharp ≤ δ := by
  apply necessary_of_finite
  intro t ht
  let n := t^2 * t^3
  let e : Fin (t^2) × Fin (t^3) ↪ BooleanFunction n :=
    finProdFinEquiv.toEmbedding.trans (coordinate n)
  obtain ⟨c,hc,E,hE,hI,hF,L,hl⟩ := h n (finalUnit n)
  exact finite_necessity ht L e (by simp [hl,complement]) hc
    (fun A ha => by simp [hl,final_rank A ha])

theorem price_iff : EveryPrice δ ↔ Real.sqrt 3 - 1 ≤ δ :=
  ⟨fun h => price_necessary (price_scales h), fun h => from_ranks (sufficient h)⟩

theorem scaled_price_iff : ScaledPrices δ ↔ Real.sqrt 3 - 1 ≤ δ :=
  ⟨price_necessary,fun h => price_scales (from_ranks (sufficient h))⟩
end QGCT.Intersection
