module

public import QGCT.Masking.QueryPairsSeparation

/-!
# The augmented complex on a set of directions

Use finite complex combinations of direction lists, allowing
repetitions. The boundary deletes one entry with alternating signs.
Prepending an entry contracts this complex.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open scoped Classical

namespace Coherent.Pairs

abbrev Chain (D : Type*) := List D →₀ ℂ

namespace Chain

variable {D : Type*}

def prepend (a : D) : Chain D →ₗ[ℂ] Chain D :=
  Finsupp.lmapDomain ℂ ℂ (List.cons a)

@[simp] theorem prepend_single (a : D) (L : List D) (z : ℂ) :
    prepend a (Finsupp.single L z) = Finsupp.single (a::L) z :=
  Finsupp.mapDomain_single

@[simp] theorem prepend_nil (a : D) (Z : Chain D) : prepend a Z [] = 0 := by
  induction Z using Finsupp.induction with
  | zero => simp
  | single_add L z W _ _ ih => simp [ih]

@[simp] theorem prepend_cons (a b : D) (Z : Chain D) (L : List D) :
    prepend a Z (b::L) = if b = a then Z L else 0 := by
  induction Z using Finsupp.induction with
  | zero => simp
  | single_add U z W _ _ ih =>
    by_cases h : b = a
    · subst b; simp [ih,Finsupp.single_apply]
    simp [ih,h]

def faces : List D → Chain D
  | [] => 0
  | a::L => Finsupp.single L 1 - prepend a (faces L)

def boundary : Chain D →ₗ[ℂ] Chain D := Finsupp.linearCombination ℂ faces

@[simp] theorem boundary_single (L : List D) (z : ℂ) :
    boundary (Finsupp.single L z) = z • faces L := Finsupp.linearCombination_single ..

theorem contract (a : D) (Z : Chain D) : boundary (prepend a Z) = Z - prepend a (boundary Z) := by
  induction Z using Finsupp.induction with
  | zero => simp
  | single_add L z W _ _ ih =>
    simp only [map_add,prepend_single,boundary_single,faces,ih,smul_sub,Finsupp.smul_single,
      smul_eq_mul,mul_one,map_smul]
    abel

@[simp] theorem boundary_faces (L : List D) : boundary (faces L) = 0 := by
  induction L with
  | nil => simp [faces]
  | cons a L ih => simp [faces,contract,ih]

@[simp] theorem square (Z : Chain D) : boundary (boundary Z) = 0 := by
  induction Z using Finsupp.induction with
  | zero => simp
  | single_add L z W _ _ ih => simp [map_smul,ih]

theorem first (L : List D) : faces L [] = if L.length = 1 then 1 else 0 := by
  cases L with
  | nil => simp [faces]
  | cons a L => cases L <;> simp [faces]

theorem at_nil [Fintype D] (Z : Chain D) : boundary Z [] = ∑ a : D, Z [a] := by
  induction Z using Finsupp.induction with
  | zero => simp
  | single_add L z W _ _ ih =>
    simp only [map_add,add_apply,sum_add_distrib,ih,boundary_single,smul_apply,
      first,smul_eq_mul]
    cases L with
    | nil => simp
    | cons a L => cases L <;> simp [Finsupp.single_apply]

theorem faces_omit (a : D) (L : List D) (h : a ∉ L) :
    ∀ T, a ∈ T → faces L T = 0 := by
  induction L with
  | nil => simp [faces]
  | cons b L ih =>
    obtain ⟨hb,hl⟩ := not_or.mp (mt List.mem_cons.mpr h)
    intro T ht
    have hT : T ≠ L := by rintro rfl; contradiction
    rw [faces,sub_apply,Finsupp.single_eq_of_ne hT,zero_sub,neg_eq_zero]
    cases T with
    | nil => simp
    | cons c T =>
      rw [prepend_cons]
      split
      · subst c
        exact ih hl T ((List.mem_cons.mp ht).resolve_left hb)
      rfl

theorem boundary_omit {a : D} {Z : Chain D} (h : ∀ T, a ∈ T → Z T = 0) :
    ∀ T, a ∈ T → boundary Z T = 0 := by
  induction Z using Finsupp.induction with
  | zero => simp
  | single_add L z W hw hz ih =>
    have hl : a ∉ L := by
      intro ha
      have he := h L ha
      simp [Finsupp.notMem_support_iff.mp hw,hz] at he
    have he : ∀ T, a ∈ T → W T = 0 := by
      intro T ht
      have hT : T ≠ L := by rintro rfl; contradiction
      simpa [Finsupp.single_eq_of_ne hT] using h T ht
    intro T ht
    simp [boundary_single,faces_omit a L hl T ht,ih he T ht]

theorem agrees {a : D} {Z W : Chain D} (h : ∀ T, a ∈ T → Z T = W T) (L : List D) (ha : a ∈ L) :
    boundary Z L = boundary W L := by
  have he : ∀ T, a ∈ T → (Z-W) T = 0 := fun T ht => by simp [h T ht]
  simpa [sub_eq_zero] using boundary_omit he L ha

end Chain

end Coherent.Pairs

end QGCT.Masking
