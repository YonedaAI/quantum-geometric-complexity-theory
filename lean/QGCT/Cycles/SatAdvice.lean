module

public import QGCT.Cycles.SatSelector
public import CslibFrontier.Computability.Complexity.Classes.NP.Closure

/-!
# Separating uniform SAT complexity from a single length bit

The length selector can be read back by a fixed polynomial family of
inputs on which the original and comparison languages disagree. Padding
recovers the original SAT problem regardless of the selector.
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

def marker (n : ℕ) : List Bool :=
  let v := List.replicate (n-5) true
  header (parityBit v) ++ v

theorem marker_length (hn : 5 ≤ n) : (marker n).length = n := by
  simp [marker,header]
  omega

theorem marker_face (n : ℕ) : face (marker n) = true :=
  (face_header _ _).mpr (padding_closed _)

theorem marker_even (n : ℕ) : parityBit (marker n) = false := by
  let w := List.replicate (n-5) true
  change parityBit (true :: parityBit w :: false :: true :: false :: w) = false
  simp only [parity_cons]
  cases parityBit w <;> rfl

theorem marker_time : ComputableInPolyTime marker encUnary encBits := by
  have hs := ComputableInPolyTime.unary_sub' (ComputableInPolyTime.id' (encIn := encUnary))
    (ComputableInPolyTime.const 5)
  have hv := (ComputableInPolyTime.bitsReplicate true).comp hs
  have hh : ComputableInPolyTime header encBool encBits := .of_finite _
  exact (hh.comp (parity_computable.comp hv)).bitsAppend hv

theorem mem_on_face {x : List Bool} (hx : face x = true) : x ∈ sat.language := by
  obtain ⟨a,t,rfl⟩ : ∃ a t, x = a :: t := by
    obtain ⟨b,v,rfl,_⟩ := (face_iff x).mp hx
    exact ⟨_,_,rfl⟩
  rw [Description.accepts, sat_length, Polynomial.eval_X]
  exact ⟨false :: List.replicate t.length false,by simp,face_check hx _ _⟩

theorem rival_face_iff {x : List Bool} (hx : face x = true) :
    x ∈ rival.language ↔ parityBit x = true := by
  rw [Description.accepts, rival_length, Polynomial.eval_X]
  have he (w : List Bool) : rival.check (x,w) = parityBit x := ite_eq_left hx
  constructor
  · rintro ⟨w,_,hw⟩
    exact (he w).symm.trans hw
  intro h
  exact ⟨List.replicate x.length false, List.length_replicate,(he _).trans h⟩

theorem rival_else_iff {x : List Bool} (hx : face x ≠ true) :
    x ∈ rival.language ↔ x ∈ sat.language := by
  rw [Description.accepts, Description.accepts, rival_length, sat_length]
  have he (w : List Bool) : rival.check (x,w) = sat.check (x,w) :=
    ite_eq_right (t := parityBit x) hx
  exact exists_congr fun w => and_congr Iff.rfl (iff_of_eq (congrArg (· = true) (he w)))

theorem distinct_mark (n : ℕ) : marker n ∈ sat.language ∧ marker n ∉ rival.language := by
  refine ⟨mem_on_face (marker_face _),?_⟩
  rw [rival_face_iff (marker_face _),marker_even]
  simp

theorem eventually_separated : separated sat rival 4 := by
  intro n hn
  exact ⟨marker n,marker_length hn,iff_of_true (distinct_mark n).1 (distinct_mark n).2⟩

theorem exact_advice : ∃ v, Rising sat rival 4 v :=
  rising_exists sat_length rival_length eventually_separated

def permission (v : ℕ → Bool) : Set ℕ := {n | v n = false}

def byLength (v : ℕ → Bool) : Set (List Bool) := {x | x.length ∈ permission v}

def outsideFace : Set (List Bool) := {x | ((!face x) || parityBit x) = true}

theorem outsideFace_time : outsideFace ∈ P encBits :=
  ⟨_, ComputableInPolyTime.bool_or.comp
    ((ComputableInPolyTime.bool_not.comp face_computable).prod parity_computable),fun _ => Iff.rfl⟩

theorem split_selected (v : ℕ → Bool) :
    selected sat rival v = {x | x ∈ sat.language} ∩ (outsideFace ∪ byLength v) := by
  ext x
  change x ∈ (pick sat rival (v x.length)).language ↔
    x ∈ sat.language ∧ (((!face x) || parityBit x) = true ∨ v x.length = false)
  cases b : v x.length
  · simp [pick]
  change x ∈ rival.language ↔ _
  cases hx : face x
  · rw [rival_else_iff (by simp [hx])]
    simp
  rw [rival_face_iff hx]
  simp [mem_on_face hx]

theorem original_reduction (v : ℕ → Bool) :
    PolyTimeReducible encBits encBits sat.language (selected sat rival v) := by
  refine ⟨fun x => padding ++ x, by fun_prop, fun x => ?_⟩
  change x ∈ sat.language ↔ (padding ++ x) ∈ (pick sat rival (v (padding ++ x).length)).language
  unfold pick
  split
  · exact (padded_mem x).symm.trans (padded_rival x).symm
  exact (padded_mem x).symm

theorem byLength_reduction (v : ℕ → Bool) :
    PolyTimeReducible encBits encUnary (byLength v) (permission v) :=
  ⟨List.length, ComputableInPolyTime.length_bits, fun _ => Iff.rfl⟩

theorem permission_reduction {v : ℕ → Bool} (hv : ∀ n ≤ 4, v n = false) :
    PolyTimeReducible encUnary encBits (permission v) (selected sat rival v) := by
  let f (n : ℕ) := if decide (n ≤ 4) then [] else marker n
  refine ⟨f, (ComputableInPolyTime.unary_le' .id' (.const 4)).ite' (.const []) marker_time,
    fun n => ?_⟩
  by_cases hn : n ≤ 4
  · have h0 : [] ∈ sat.language := by
      rw [Description.accepts, sat_length, Polynomial.eval_X]
      exact ⟨[],rfl,empty_sat⟩
    change v n = false ↔ f n ∈ (pick sat rival (v (f n).length)).language
    simp [f,hn,hv n hn,hv 0 (by decide),pick,h0]
  change v n = false ↔ f n ∈ (pick sat rival (v (f n).length)).language
  rw [show f n = marker n by simp [f,hn], marker_length (by omega)]
  cases v n <;> simp [pick,(distinct_mark n).1,(distinct_mark n).2]

theorem uniform_iff (v : ℕ → Bool) :
    uniformChoice v ↔ permission v ∈ P encUnary := by
  constructor
  · intro h
    let r (n : ℕ) := List.replicate n false
    have ht : ComputableInPolyTime r encUnary encBits := .bitsReplicate false
    refine ⟨_,ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.comp h ht),?_⟩
    intro n
    change v n = false ↔ (!v (r n).length) = true
    simp [r]
  rintro ⟨f,hf,he⟩
  have h : (fun x : List Bool => v x.length) = fun x => !f x.length := by
    funext x
    have hh : v x.length = false ↔ f x.length = true := he _
    cases a : v x.length <;> cases b : f x.length <;> simp_all
  rw [uniformChoice,h]
  exact ComputableInPolyTime.bool_not.comp (hf.comp ComputableInPolyTime.length_bits)

theorem selected_P {v : ℕ → Bool} (hv : ∀ n ≤ 4, v n = false) :
    selected sat rival v ∈ P encBits ↔ sat.language ∈ P encBits ∧ uniformChoice v := by
  rw [uniform_iff]
  constructor
  · exact fun h => ⟨(original_reduction v).mem_P h,(permission_reduction hv).mem_P h⟩
  rintro ⟨ha,hb⟩
  rw [split_selected]
  exact inter_mem_P ha (union_mem_P outsideFace_time ((byLength_reduction v).mem_P hb))

theorem selected_NP {v : ℕ → Bool} (hv : ∀ n ≤ 4, v n = false) :
    selected sat rival v ∈ NP encBits ↔ permission v ∈ NP encUnary := by
  constructor
  · exact fun h => (permission_reduction hv).mem_NP h
  intro h
  rw [split_selected]
  exact inter_mem_NP sat.in_NP (union_mem_NP (P_subset_NP outsideFace_time)
    ((byLength_reduction v).mem_NP h))

theorem selected_complete {v : ℕ → Bool} (hv : ∀ n ≤ 4, v n = false) :
    NPComplete encBits (selected sat rival v) ↔ permission v ∈ NP encUnary := by
  have hc : NPComplete encBits sat.language := by rw [sat_language]; exact complete
  exact ⟨fun h => (selected_NP hv).mp h.1, fun h =>
    ⟨(selected_NP hv).mpr h,hc.2.trans (original_reduction v)⟩⟩

theorem byLength_small (v : ℕ → Bool) : byLength v ∈ PPolyOn encBits := by
  let L : Language Bool := byLength v
  have hl : L ∈ PPoly := by
    apply PPoly.of_slice_const (fun n => !v n)
    intro n x
    rw [Bool.eq_iff_iff,Language.slice_eq_true_iff]
    change v (List.ofFn x).length = false ↔ _
    simp
  exact ⟨L,hl,fun _ => Iff.rfl⟩

theorem selected_PPoly (v : ℕ → Bool) :
    selected sat rival v ∈ PPolyOn encBits ↔ sat.language ∈ PPolyOn encBits := by
  refine ⟨(original_reduction v).mem_PPolyOn,fun h => ?_⟩
  rw [split_selected]
  exact PPolyOn.inf h (PPolyOn.sup (P_subset_PPolyOn outsideFace_time) (byLength_small v))

theorem advice_alternative {v : ℕ → Bool} (h : Rising sat rival 4 v) :
    YonedaAI.UniformGoal ∨ ¬uniformChoice v := by
  rw [uniform_sat]
  exact not_and_or.mp (mt (selected_P h.1).mpr (h.outside sat_length rival_length))

theorem advice_NP_obstruction {v : ℕ → Bool} (h : Rising sat rival 4 v)
    (hp : permission v ∈ NP encUnary) : YonedaAI.UniformGoal := by
  intro he
  exact h.outside sat_length rival_length (he.symm ▸ (selected_NP h.1).mpr hp)

end PrefixGeometry

end QGCT.Cycles
