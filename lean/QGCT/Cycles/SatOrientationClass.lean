module

public import QGCT.Cycles.SatOrientationTransfer

/-!
# All uniform languages with the same pair data

Exactly the nonconstant rows are forced. A polynomial predicate can
supply the remaining positive answers arbitrarily.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace PrefixGeometry
open Cslib Cslib.Encoding Cslib.Complexity Cslib.Circuits.Boolean
open Turing.MultiTapeTM QGCT.Prefix

open Switching Switching.Profiles

variable {n r : ℕ}

namespace Orientation

open Cslib.Logic.PL
variable {A B D : Description} {R : List Bool → Bool}

open Anchor (bits bits_word)

def zeros (x : List Bool) := List.replicate x.length false

def baseBit (B : Description) (x : List Bool) := B.check (x,zeros x)

theorem baseBit_time (B : Description) : Legal (baseBit B) :=
  B.efficient.comp (ComputableInPolyTime.id'.prod
    ((ComputableInPolyTime.bitsReplicate false).comp ComputableInPolyTime.length_bits))

def mixedRows (B : Description) : Set (List Bool) :=
  {x | ∃ w : List Bool, w.length = x.length ∧ B.check (x,w) ≠ baseBit B x}

def chosen (B : Description) : Set (List Bool) := {x | baseBit B x = true}

theorem chosen_poly (B : Description) : chosen B ∈ P encBits :=
  ⟨_,baseBit_time B,fun _ => Iff.rfl⟩

theorem language_split (hB : B.length = Polynomial.X) (x : List Bool) :
    x ∈ B.language ↔ x ∈ mixedRows B ∨ x ∈ chosen B := by
  rw [Description.accepts,hB,Polynomial.eval_X]
  by_cases hx : baseBit B x = true
  · refine ⟨fun _ => Or.inr hx,fun _ => ⟨zeros x,List.length_replicate,hx⟩⟩
  have hz := Bool.eq_false_iff.mpr hx
  refine ⟨?_,?_⟩
  · rintro ⟨w,hw,he⟩
    exact Or.inl ⟨w,hw,by rw [hz,he];decide⟩
  rintro (⟨w,hw,he⟩|h)
  · rw [hz] at he
    exact ⟨w,hw,Bool.eq_true_of_not_eq_false he⟩
  exact (hx h).elim

theorem Relates.at_words (h : ∀ n, Relates B D n) (x w : List Bool) (hw : w.length = x.length) :
    (D.check (x,w) ^^ baseBit D x) = (B.check (x,w) ^^ baseBit B x) := by
  have hz : (zeros x).length = x.length := List.length_replicate
  have he := h x.length x.get (bits w hw) (bits (zeros x) hz)
  simp only [rows,List.ofFn_get,bits_word] at he
  exact he

theorem Relates.mixed_eq (h : ∀ n, Relates B D n) : mixedRows D = mixedRows B := by
  ext x
  refine exists_congr fun w => and_congr_right fun hw => ?_
  have aux : ∀ a b c d : Bool, (a ^^ b) = (c ^^ d) → (a ≠ b ↔ c ≠ d) := by decide
  exact aux _ _ _ _ (Relates.at_words h x w hw)

theorem Relates.classify (h : ∀ n, Relates B D n) (hd : D.length = Polynomial.X) :
    (D.language : Set (List Bool)) = mixedRows B ∪ chosen D := by
  ext x
  rw [← Relates.mixed_eq h]
  exact language_split hd x

def chooseSign (B : Description) {f : List Bool → Bool} (hf : Legal f) : Description where
  length := Polynomial.X
  check p := B.check p ^^ (baseBit B p.1 ^^ f p.1)
  efficient := ComputableInPolyTime.bool_xor.comp
    (B.efficient.prod ((ComputableInPolyTime.bool_xor.comp
      ((baseBit_time B).prod hf)).comp (ComputableInPolyTime.fst encBits encBits)))

theorem choose_pair (B : Description) {f : List Bool → Bool} (hf : Legal f) :
    PairData B (chooseSign B hf) :=
  (pair_iff B _).mpr ⟨_,ComputableInPolyTime.bool_xor.comp ((baseBit_time B).prod hf),
    fun _ _ => rfl⟩

theorem choose_base (B : Description) {f : List Bool → Bool} (hf : Legal f) :
    baseBit (chooseSign B hf) = f := by
  funext x
  change (baseBit B x ^^ (baseBit B x ^^ f x)) = f x
  cases baseBit B x <;> cases f x <;> rfl

theorem choose_language (B : Description) {f : List Bool → Bool} (hf : Legal f) :
    ((chooseSign B hf).language : Set (List Bool)) = mixedRows B ∪ {x | f x = true} := by
  rw [Relates.classify (choose_pair B hf).relates rfl,chosen,choose_base]

theorem exact_class (B : Description) (L : Set (List Bool)) :
    (∃ D : Description, D.length = Polynomial.X ∧
      (∀ n, Relates B D n) ∧ (D.language : Set (List Bool)) = L) ↔
    ∃ E ∈ P encBits, L = mixedRows B ∪ E := by
  constructor
  · rintro ⟨D,hd,h,rfl⟩
    exact ⟨_,chosen_poly D,Relates.classify h hd⟩
  rintro ⟨E,⟨f,hf,he⟩,rfl⟩
  refine ⟨chooseSign B hf,rfl,(choose_pair B hf).relates,?_⟩
  rw [choose_language,show {x | f x = true} = E from Set.ext fun x => (he x).symm]

theorem mixed_mem_NP (B : Description) : mixedRows B ∈ NP encBits := by
  let hf : Legal (fun _ => false) := .const false
  have he : ((chooseSign B hf).language : Set (List Bool)) = mixedRows B := by
    rw [choose_language]
    ext x
    simp
  rw [← he]
  exact Description.in_NP _

theorem zero_reject {x : List Bool} (h : x ∉ sat.language) : x ∉ mixedRows sat :=
  fun he => h ((language_split sat_length x).mpr (Or.inl he))

def unitYes := encCNF (uniform 0 0 true)

theorem unitYes_mixed : unitYes ∈ mixedRows sat := by
  refine ⟨List.replicate unitYes.length true,List.length_replicate,?_⟩
  have hl : unitYes.length = 11 := rfl
  have hp := (uniform_check 0 0 true (List.replicate unitYes.length true)).mpr (by rw [hl]; rfl)
  have hm : sat.check (unitYes,zeros unitYes) ≠ true := by
    rw [ne_eq,unitYes,uniform_check]
    decide
  exact fun he => hm (he.symm.trans hp)

theorem mixed_complete : NPComplete encBits (mixedRows sat) := by
  have hp : NPComplete encBits sat.language := by rw [sat_language]; exact complete
  refine ⟨mixed_mem_NP sat,hp.2.trans ?_⟩
  refine ⟨fun x => if baseBit sat x then unitYes else x,
    (baseBit_time sat).ite' (.const _) .id',fun x => ?_⟩
  change x ∈ sat.language ↔ _
  rw [language_split sat_length]
  by_cases hx : baseBit sat x = true
  · exact iff_of_true (Or.inr hx) (by simp only [hx,ite_true]; exact unitYes_mixed)
  simp [hx,chosen]

open FiniteField PowerSeries QGCT.Langlands QGCT.Langlands.Arithmetic

variable {k : Type*} [Field k] [Fintype k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {a : ℕ} [NeZero a] {H : Subgroup (Gal(Extension k p a / k))}
    [Fintype (Gal(Extension k p a / k) ⧸ H)] [DecidableEq (Gal(Extension k p a / k) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s t : CosetSection H)


theorem arithmetic_class (B : Description) (L : Set (List Bool)) :
    (∃ D : Description, D.length = Polynomial.X ∧
      (∀ n, ∀ J T U : Finset (Fin n),
        correlation h s B J T U = correlation h t D J T U) ∧
      (D.language : Set (List Bool)) = L) ↔ ∃ E ∈ P encBits, L = mixedRows B ∪ E := by
  simp only [correlation_iff]
  exact exact_class B L

end Orientation

end PrefixGeometry

end QGCT.Cycles
