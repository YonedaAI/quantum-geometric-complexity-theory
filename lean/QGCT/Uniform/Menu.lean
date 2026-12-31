module

public import QGCT.Uniform.Conserving
import Mathlib.Data.Set.Finite.List

/-!
# Constant length advice

An arbitrary choice among a fixed finite set of polynomial-time
languages at each length is exactly a constant number of advice bits.
No computability condition on the length choices is imposed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Complexity Cslib.Encoding Filter QGCT.Uniform.Search
open scoped Classical

namespace QGCT.Uniform.Level

def Separates (A B : Set Word) :=
  ∃ S : Set (Set Word), S.Finite ∧ S ⊆ P encBits ∧
    ∀ n, ∃ L ∈ S, ∀ x : Word, x.length = n → (x ∈ A → x ∈ L) ∧ (x ∈ B → x ∉ L)

def Advice (A : Set Word) :=
  ∃ S : Set (Set Word), S.Finite ∧ S ⊆ P encBits ∧
    ∀ n, ∃ L ∈ S, ∀ x : Word, x.length = n → (x ∈ A ↔ x ∈ L)

variable {A B : Set Word}

theorem of_poly (ha : A ∈ P encBits) : Advice A :=
  ⟨{A},Set.finite_singleton _,Set.singleton_subset_iff.mpr ha,
    fun _ => ⟨A,Set.mem_singleton _,fun _ _ => Iff.rfl⟩⟩

theorem advice_iff : Advice A ↔ Separates A Aᶜ := by
  constructor
  · rintro ⟨S,hs,hp,h⟩
    refine ⟨S,hs,hp,fun n => ?_⟩
    obtain ⟨L,hl,he⟩ := h n
    exact ⟨L,hl,fun x hx => ⟨(he x hx).mp,mt (he x hx).mpr⟩⟩
  rintro ⟨S,hs,hp,h⟩
  refine ⟨S,hs,hp,fun n => ?_⟩
  obtain ⟨L,hl,he⟩ := h n
  exact ⟨L,hl,fun x hx => ⟨(he x hx).1,not_imp_not.mp (he x hx).2⟩⟩

theorem finite_answers (k : ℕ) : (Set.range (saturate base k)).Finite := by
  let c (x : Word) (i : Fin k) : Bool := decide (x ∈ base i)
  apply (Set.finite_range (fun S : Set (Fin k → Bool) => c ⁻¹' S)).subset
  rintro _ ⟨A,rfl⟩
  refine ⟨c '' A,?_⟩
  ext x
  constructor
  · rintro ⟨y,hy,he⟩
    refine ⟨y,hy,fun i hi => ?_⟩
    simpa [c] using congrFun he.symm ⟨i,hi⟩
  rintro ⟨y,hy,he⟩
  refine ⟨y,hy,funext (fun i => ?_)⟩
  simp [c,he i i.isLt]

theorem recurrent (hd : Disjoint A B) (hn : ¬ Separates A B) :
    Recurrent (fun z => z.1 ∈ A ∧ z.2 ∈ B) := by
  intro k
  by_contra h
  obtain ⟨t,ht⟩ := eventually_atTop.mp (not_frequently.mp h)
  let E := A ∩ {x : Word | x.length ≤ t}
  have he : E.Finite := (List.finite_length_le Bool t).subset Set.inter_subset_right
  apply hn
  refine ⟨insert E (Set.range (saturate base k)),(finite_answers k).insert E,?_,fun n => ?_⟩
  · rintro L (rfl|⟨V,rfl⟩)
    · exact he.mem_P
    exact saturation base base_poly k V
  by_cases hnt : n ≤ t
  · refine ⟨E,Set.mem_insert _ _,fun x hx => ⟨fun h => ⟨h,hx.le.trans hnt⟩,?_⟩⟩
    exact fun hb ha => Set.disjoint_left.mp hd ha.1 hb
  let V := A ∩ {x : Word | x.length = n}
  refine ⟨saturate base k V,Set.mem_insert_of_mem _ ⟨V,rfl⟩,fun x hx => ⟨?_,?_⟩⟩
  · exact fun ha => ⟨x,⟨ha,hx⟩,fun _ _ => Iff.rfl⟩
  rintro hb ⟨y,⟨hy,hy'⟩,hs⟩
  have hxy : y ≠ x := fun he => Set.disjoint_left.mp hd hy (he.symm ▸ hb)
  have hl : y.length = n := hy'
  exact ht (n-1) (by omega) ⟨(y,x),⟨show y.length = _ by omega,
    show x.length = _ by omega,hxy,fun i hi => (hs i hi).symm⟩,hy,hb⟩

theorem Advice.agrees (h : Advice A) {S : Quiet} (he : Preserves S.pair) :
    ∀ᶠ n in atTop, agree S.pair A n := by
  obtain ⟨L,hl,hp,hh⟩ := h
  filter_upwards [(eventually_all_finite hl).mpr fun T ht => S.quiet T (hp ht)] with n hn
  obtain ⟨T,ht,he'⟩ := hh (n+1)
  exact (he' _ (he n false)).trans ((hn T ht).trans (he' _ (he n true)).symm)

theorem Advice.compact (h : Advice A) {S : Quiet} (he : Preserves S.pair) :
    IsCompactOperator ((detect A).commutator S.pair) := by
  apply finite_rows_compact
  filter_upwards [(swap_cofinite_iff S.pair (P := (· ∈ A))).mpr (h.agrees he)] with x hx
  intro v
  rw [Reading.at_word]
  simp [detect_value,hx]

end QGCT.Uniform.Level
