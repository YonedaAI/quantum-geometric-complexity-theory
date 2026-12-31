module

public import QGCT.Quantum.SatTraceFeatures

/-!
# Gate contexts on the exact SAT restriction
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatTrace

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL
open QGCT.BooleanSemantics QGCT.Quantum.Universal

open scoped Classical

variable {n k d m : ℕ} {p : Program signature n k}

variable {S T U : Block n k} {s t : Signs n k} {x y : BitString n}
    {X : Finset (BitString n)} {I : Type}

variable {A : Type} [Fintype A] {B : Type} [Fintype B]

/-- The words served by any one of an arbitrary family of tests.
Every test chooses its own partition and dictionary. -/
def served (p : Program signature n k) (d m : ℕ) (J : Finset I)
    (cut : I → Block n k) (r : I → BitString n → B) (f : I → BitString n → A → Bool) :=
  univ.filter fun x => ∃ i ∈ J, Balanced d (cut i) ∧ Classified p (cut i) (r i) (f i) m x

theorem served_bound (h : Overlap p) (d m : ℕ) (J : Finset I)
    (cut : I → Block n k) (r : I → BitString n → B) (f : I → BitString n → A → Bool) :
    (served p d m J cut r f).card ≤ J.card * (2^(n-d) * (Fintype.card B * (small A m).card)) := by
  let X := fun i => univ.filter fun x => Balanced d (cut i) ∧ Classified p (cut i) (r i) (f i) m x
  have hs : served p d m J cut r f ⊆ J.biUnion X := by
    intro x hx
    obtain ⟨i,hi,he⟩ := (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  refine ((card_le_card hs).trans card_biUnion_le).trans ?_
  rw [← smul_eq_mul,← sum_const]
  refine sum_le_sum fun i _ => ?_
  by_cases hb : Balanced d (cut i)
  · exact classified_bound h hb (r i) (f i) (fun _ hx => (mem_filter.mp hx).2.2)
  have he : X i = ∅ := by ext; simp [X,hb]
  rw [he,card_empty]
  exact Nat.zero_le _

theorem classified_cover (h : Overlap p) (hd : d ≤ n) (J : Finset I)
    (cut : I → Block n k) (r : I → BitString n → B) (f : I → BitString n → A → Bool)
    (hc : ∀ x, ∃ i ∈ J, Balanced d (cut i) ∧ Classified p (cut i) (r i) (f i) m x) :
    2^d ≤ J.card * (Fintype.card B * (small A m).card) := by
  have hs := served_bound h d m J cut r f
  have hu : served p d m J cut r f = univ :=
    eq_univ_of_forall fun x => mem_filter.mpr ⟨mem_univ _,hc x⟩
  rw [hu,card_univ,words,Nat.mul_left_comm] at hs
  apply le_of_mul_le_mul_left _ (show 0 < 2^(n-d) by positivity)
  rw [← pow_add,Nat.sub_add_cancel hd]
  exact hs

def Local (S : Block n k) (g : Signs n k → Bool) :=
  ∀ s t, agree S s t → g s = g t

/-- Retaining the signal value, the complementary assignment and m extra
signs forces acceptance. The extra signs may be chosen after seeing x. -/
def Context (p : Program signature n k) (S : Block n k) (g : Signs n k → Bool)
    (m : ℕ) (x : BitString n) :=
  ∃ P : Block n k, P.card ≤ m ∧ ∀ s,
    agree Sᶜ s (trace p x) → agree P s (trace p x) →
    g s = g (trace p x) → Accepts p s

lemma to_classified {g : Signs n k → Bool} (hg : Local S g) (hc : Context p S g m x) :
    Classified p S (g ∘ trace p) (trace p) m x := by
  obtain ⟨P,hp,he⟩ := hc
  refine ⟨P,hp,?_⟩
  intro y hy ha
  apply he _ (mix_right _ _ _)
  · intro w hw
    by_cases hs : w ∈ S
    · exact (mix_left _ _ _ w hs).trans (ha w hw).symm
    exact mix_right _ _ _ w (mem_compl.mpr hs)
  exact (hg _ _ (mix_left _ _ _)).trans hy.symm

/-- A semantic size tradeoff. The signal family can be arbitrary, including
all wires of an unrestricted shared DAG. -/
theorem context_cover (h : Overlap p) (hd : d ≤ n) (J : Finset I)
    (cut : I → Block n k) (g : I → Signs n k → Bool)
    (hl : ∀ i, Local (cut i) (g i))
    (hc : ∀ x, ∃ i ∈ J, Balanced d (cut i) ∧ Context p (cut i) (g i) m x) :
    2^d ≤ J.card * (2 * (small (Wire n k) m).card) := by
  have h₀ (x) : ∃ i ∈ J, Balanced d (cut i) ∧
      Classified p (cut i) (g i ∘ trace p) (trace p) m x := by
    obtain ⟨i,hi,hb,he⟩ := hc x
    exact ⟨i,hi,hb,to_classified (hl i) he⟩
  simpa only [Fintype.card_bool] using
    classified_cover h hd J cut (fun i => g i ∘ trace p) (fun _ => trace p) h₀

end QGCT.Quantum.SatTrace
