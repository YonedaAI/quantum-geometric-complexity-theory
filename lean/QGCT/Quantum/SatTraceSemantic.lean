module

public import QGCT.Quantum.SatTraceCircuit

/-!
# Semantic restrictions on ordinary finite Boolean circuits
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

variable {L : ℕ} {D W : Finset (Fin L)}

lemma word_mix (p : Program signature n k) (D : Finset (Fin (width p))) (s t : Signs n k) :
    word p (mix (pull p D) s t) = BooleanSemantics.mix D (word p s) (word p t) := by
  funext i
  cases he : (layout p).get i with
  | inl b =>
    unfold BooleanSemantics.mix word
    rw [he]
    split <;> rfl
  | inr w =>
    rw [← pos_unique he,BooleanSemantics.mix,word_pos]
    simp [mix]

/-- Balance is only required on the nominated input positions. -/
def Splits (W D : Finset (Fin L)) :=
  W.card ≤ 3*(W ∩ D).card ∧ W.card ≤ 3*(W ∩ Dᶜ).card

def marked (p : Program signature n k) : Finset (Fin (width p)) :=
  univ.image (fun i => pos p (.input i))

lemma card_marked (p : Program signature n k) : (marked p).card = n := by
  have hi : Function.Injective (fun i => pos p (.input i)) :=
    fun _ _ e => Wire.input.inj (pos_injective _ e)
  rw [marked,card_image_of_injective _ hi,card_univ,Fintype.card_fin]

lemma marked_mass (p : Program signature n k) (D : Finset (Fin (width p))) :
    (marked p ∩ D).card = mass (pull p D) := by
  let f := fun i => pos p (.input i)
  have hi : Function.Injective f := fun _ _ e => Wire.input.inj (pos_injective p e)
  have he : marked p ∩ D = (primary (pull p D)).image f := by
    ext j
    rw [marked,mem_inter,mem_image,mem_image]
    constructor
    · rintro ⟨⟨i,_,rfl⟩,h⟩
      exact ⟨i,mem_primary.mpr (mem_pull.mpr h),rfl⟩
    rintro ⟨i,hi,rfl⟩
    exact ⟨⟨i,mem_univ _,rfl⟩,mem_pull.mp (mem_primary.mp hi)⟩
  rw [he,card_image_of_injective _ hi]
  rfl

lemma split_balanced {D : Finset (Fin (width p))}
    (hs : Splits (marked p) D) (hd : 3*d ≤ n) : Balanced d (pull p D) := by
  have he : pull p Dᶜ = (pull p D)ᶜ := by ext;simp
  rw [Splits,card_marked,marked_mass,marked_mass,he] at hs
  exact ⟨by omega,by omega⟩

variable {K : Type} [Field K] {A : Type} [Fintype A]

lemma products_compose (f : BitString L → A → Bool) (e : BitString n → BitString L)
    {g : BitString L → K} (hg : g ∈ products K f m) :
    (g ∘ e) ∈ products K (f ∘ e) m := by
  induction hg using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨P,hP,rfl⟩ := hz
    exact Submodule.subset_span (Set.mem_image_of_mem _ hP)
  | zero => exact Submodule.zero_mem _
  | add u v _ _ hu hv => exact Submodule.add_mem _ hu hv
  | smul a u _ hu => exact Submodule.smul_mem _ a hu

/-- For every accepted input and requested position set W, choose any
balanced split and a degree-b test on the original DAG signals. The test
must be nonzero here and whenever nonzero on another accepted input, the
mixed word must be accepted. Both choices may depend on the input. -/
def LowDegree (K : Type) [Field K] (C : Circuit signature L 1) (b : ℕ) :=
  ∀ W : Finset (Fin L), 2 ≤ W.card →
    ∀ x, C.eval interpretation x 0 = true →
      ∃ D, Splits W D ∧ ∃ g ∈ products K (C.program.trace interpretation) b, g x ≠ 0 ∧
        ∀ y, C.eval interpretation y 0 = true → g y ≠ 0 →
          C.eval interpretation (BooleanSemantics.mix D y x) 0 = true

/-- A purely Boolean special case, matching any adaptively chosen gate
or input values. The circuit may have unrestricted sharing and negations. -/
def FewWires (C : Circuit signature L 1) (b : ℕ) :=
  ∀ W : Finset (Fin L), 2 ≤ W.card →
    ∀ x, C.eval interpretation x 0 = true →
      ∃ D, Splits W D ∧ ∃ P : Finset (Wire L C.size), P.card ≤ b ∧
        ∀ y, C.eval interpretation y 0 = true →
          matchBits (C.program.trace interpretation x) (C.program.trace interpretation y) P →
          C.eval interpretation (BooleanSemantics.mix D y x) 0 = true

lemma FewWires.low {C : Circuit signature L 1} (h : FewWires C m) (K : Type) [Field K] :
    LowDegree K C m := by
  intro W hw x hx
  obtain ⟨D,hd,P,hp,he⟩ := h W hw x hx
  let a := C.program.trace interpretation x
  refine ⟨D,hd,_,match_mem K a hp,(matching_ne_zero _ _ _).mpr (fun _ _ => rfl),?_⟩
  intro y hy hgy
  exact he y hy ((matching_ne_zero _ _ _).mp hgy)

end QGCT.Quantum.SatTrace
