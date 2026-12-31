module

public import QGCT.Uniform.Pinching

/-!
# An obstruction for all dynamics with the same propagation bound

Every computable cone has a common polynomial test Q and a subset A
in E outside P such that the defect of A is at most the defect of Q,
simultaneously for every operator supported in the cone. We allow
arbitrary compact perturbations and norm limits.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM Filter Metric
open scoped Classical

namespace QGCT.Uniform.Cone

variable {A Q : Set Word} {T : Operator} {g : ℕ → ℕ}

def bracket (S : Set Word) (V : Operator) :=
  V.comp (detect S).observable - (detect S).observable.comp V

theorem detect_ket (S : Set Word) (x : Word) :
    (detect S).observable (ket x) = if x ∈ S then ket x else 0 := by
  apply lp.ext
  funext y
  rw [Reading.observable_apply,detect_value]
  by_cases h : y = x
  · subst y
    split <;> simp
  have hz : ket x y = 0 := by simp [ket,lp.single_apply,h]
  split <;> split <;> simp [hz]

theorem entry (S : Set Word) (x y : Word) :
    bracket S T (ket x) y =
      (if x ∈ S then T (ket x) y else 0) - (if y ∈ S then T (ket x) y else 0) := by
  change T ((detect S).observable (ket x)) y - (detect S).observable (T (ket x)) y = _
  rw [detect_ket,Reading.observable_apply,detect_value]
  split <;> split <;> simp

theorem extract (ha : A ⊆ Q)
    (hd : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → T (ket x) y = 0) :
    bracket A T = cross A (bracket Q T) := by
  apply ket_ext
  intro x y
  rw [cross_entry,entry,entry]
  by_cases hx : x ∈ Q <;> by_cases hy : y ∈ Q
  · by_cases h : x = y
    · subst y; simp
    simp [hd _ hx _ hy h]
  · have h := mt (@ha y) hy
    by_cases hm : x ∈ A <;> simp [hm,h,hx,hy]
  · have h := mt (@ha x) hx
    by_cases hm : y ∈ A <;> simp [hm,h,hx,hy]
  simp [mt (@ha x) hx,mt (@ha y) hy]

def Supported (g : ℕ → ℕ) (V : Operator) := ∀ x y, Far g x y → V (ket x) y = 0

def Envelope (g : ℕ → ℕ) :=
  closure {V : Operator | ∃ S, Supported g S ∧ IsCompactOperator (V-S)}

theorem bracket_compact (S : Set Word) (h : IsCompactOperator T) :
    IsCompactOperator (bracket S T) :=
  (h.comp_clm (detect S).observable).sub (h.clm_comp (detect S).observable)

theorem essential_sub_le {S : Operator} (h : IsCompactOperator (T-S)) :
    essential T ≤ essential S := by
  by_contra! hh
  obtain ⟨K,hk,hK⟩ := (infDist_lt_iff ⟨_,zero_compact⟩).mp hh
  have hc : T-S+K ∈ compactSet := h.add (show IsCompactOperator K from hk)
  have he : essential T ≤ dist T (T-S+K) := infDist_le_dist_of_mem hc
  rw [dist_eq_norm,show T - (T-S+K) = S-K by abel] at he
  rw [dist_eq_norm] at hK
  exact he.not_gt hK

theorem essential_match {S : Operator} (B : Set Word) (h : IsCompactOperator (T-S)) :
    essential (bracket B T) = essential (bracket B S) := by
  have hc : IsCompactOperator (bracket B T - bracket B S) := by
    have he : bracket B T - bracket B S = bracket B (T-S) := by
      simp only [bracket,ContinuousLinearMap.comp_sub,ContinuousLinearMap.sub_comp]
      abel
    rw [he]
    exact bracket_compact _ h
  exact le_antisymm (essential_sub_le hc)
    (essential_sub_le (by rw [← neg_sub]; exact hc.neg))

theorem continuous_cost (B : Set Word) : Continuous (fun V => essential (bracket B V)) := by
  exact (continuous_infDist_pt compactSet).comp
    (show Continuous (bracket B) by unfold bracket; fun_prop)

theorem dominated (ha : A ⊆ Q)
    (hf : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → Far g x y) (ht : T ∈ Envelope g) :
    essential (bracket A T) ≤ essential (bracket Q T) := by
  have hc : IsClosed {V | essential (bracket A V) ≤ essential (bracket Q V)} :=
    isClosed_le (continuous_cost A) (continuous_cost Q)
  refine closure_minimal ?_ hc ht
  rintro V ⟨S,hs,hk⟩
  change essential (bracket A V) ≤ essential (bracket Q V)
  rw [essential_match A hk,essential_match Q hk,
    extract ha (fun x hx y hy h => hs _ _ (hf _ hx _ hy h))]
  exact cross_essential _ _

open Cslib.Complexity.Ladner in
theorem hard_in_E (hq : Q ∈ P encBits) (hi : Q.Infinite) :
    ∃ B ⊆ Q, B ∈ E encBits ∧ B ∉ P encBits := by
  refine ⟨Q ∩ Palette.cell 2 0,Set.inter_subset_left,?_,fun hp => ?_⟩
  · obtain ⟨f,hf,hQ⟩ := hq
    have := Palette.stage_poly 2
    have he := setOf_index_mem_E_of_computableInPolyTime
      (sel := fun n => f (word n) && decide ((Palette.stage 2 n - 1) % 2 = 0)) (by fun_prop)
    convert he using 1
    ext x
    simp [Palette.cell,Palette.color,word_index,hQ]
  obtain ⟨x,⟨_,hx⟩,hy⟩ := Palette.hit (i := 1) (m := 2) (by decide) hp
    (Palette.hit_infinite (by decide) hq hi)
  exact Nat.zero_ne_one ((show Palette.color 2 x = 0 from hx).symm.trans hy)

theorem obstruction (hg : IsComputable g encUnary encUnary) :
    ∃ Q ∈ P encBits, ∃ A ⊆ Q, A ∈ E encBits ∧ A ∉ P encBits ∧
      ∀ V ∈ Envelope g, essential (bracket A V) ≤ essential (bracket Q V) := by
  obtain ⟨Q,hq,hi,hf⟩ := escape hg
  obtain ⟨A,ha,he,hp⟩ := hard_in_E hq hi
  exact ⟨Q,hq,A,ha,he,hp,fun _ => dominated ha hf⟩

end QGCT.Uniform.Cone
