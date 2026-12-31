module

public import QGCT.Consistency.Index
public import CslibFrontier.Computability.Complexity.Problems.TwoSAT.Completeness
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.PolyTime
public import CslibFrontier.Computability.Complexity.Problems.EUThreeSAT

/-!
# The binary-clause boundary is attainable in uniform polynomial time

The existing CSLib theorem on two-literal clauses supplies a single
uniform language. It passes every local test whose parent has width
at most two, including the exponentially many independent blocks
used in the quadratic lower bound.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix QGCT.Deletion

variable {d p q m n b k j : ℕ} {F G : Set Word} {x y z : Word}

variable {A B C : Clause ℕ} {φ ψ ρ : Formula} {a b' : Term}

open UniformDiagonalization

namespace Width

variable {f : Word → Bool} {u v w : Term} {s t : Formula}

def Binary (x : Word) := ∀ C ∈ formula x, C.length ≤ 2

def reference : Set Word := cnfDecoder.decode ⁻¹' TwoSAT

def Calibrated (F : Set Word) := ∀ x, Binary x → Right F x

theorem reference_poly : reference ∈ P encBits := by
  have hr : PolyTimeReducible encBits encCNF reference TwoSAT :=
    ⟨cnfDecoder.decode,by fun_prop,fun _ => Iff.rfl⟩
  exact hr.mem_P (NL_subset_P TwoSAT.mem_NL)

theorem reference_eq (x : Word) : x ∈ reference ↔ Binary x ∧ x ∈ sat.language := by
  rw [sat_language]
  rfl

theorem reference_calibrated : Calibrated reference := by
  intro x hx
  rw [Right,reference_eq,and_iff_right hx]

theorem next (hx : Binary x) (hs : Deletion.Split x y z) : Binary y ∧ Binary z := by
  obtain ⟨_,_,p,q,a,b,s,h,h₁,h₂⟩ := hs
  unfold Binary at *
  rw [h] at hx
  have hn := hx (a::b::s) (by simp)
  simp only [List.length_cons] at hn
  rw [h₁,h₂]
  constructor <;> intro C hc <;> simp only [List.mem_append,List.mem_cons] at hc
  all_goals
    rcases hc with hp|rfl|hq
    · exact hx _ (by simp [hp])
    · rw [List.length_cons]; omega
    exact hx _ (by simp [hq])

theorem Calibrated.passes (H : Calibrated F) (hx : Binary x) : Local F x := by
  have hr := H x hx
  refine ⟨fun ht => hr.trans ht.correct,fun y z hs => ?_⟩
  obtain ⟨hy,hz⟩ := next hx hs
  exact (hr.trans hs.correct).trans (or_congr (H y hy).symm (H z hz).symm)

theorem cofinal (b : ℕ) :
    ∃ i ≥ b, Calibrated (Uniform.Search.base i) ∧
      (∀ x, Binary x → Local (Uniform.Search.base i) x) ∧
      ∀ x, ¬ Binary x → x ∉ Uniform.Search.base i := by
  obtain ⟨i,hi,he⟩ := exists_setOf_pIndexed_eq reference_poly b
  refine ⟨i,hi,?_⟩
  rw [show Uniform.Search.base i = reference from he]
  exact ⟨reference_calibrated,fun _ h => reference_calibrated.passes h,
    fun x h hx => h ((reference_eq _).mp hx).1⟩

theorem Calibrated.price (H : Calibrated F) (hm : 315 ≤ m) :
    (m-299)^2 ≤ 32*Catalog.Split.price F m := by
  by_contra! hb
  obtain ⟨d,p,hs⟩ := Frame.every_length hm
  let f (w : Word) := decide (w ∈ F)
  have he : {w | f w = true} = F := by ext; simp [f]
  obtain ⟨x,y,z,hf,_,hw⟩ := hs.single (f := f)
    (Or.inl (by rw [he]; exact Catalog.Split.price_le.mp le_rfl)) hb
  have hh := (conflict_iff _ _ _ _).mp hf
  rw [he] at hh
  exact detects.mp hh.detect (H.passes (fun _ hc => ((hw x (by simp)).2 _ hc).2))

theorem attained (b : ℕ) :
    ∃ i ≥ b, (∀ x, Binary x → Local (Uniform.Search.base i) x) ∧
      ∀ m ≥ 315, (m-299)^2 ≤ 32*Catalog.Split.price (Uniform.Search.base i) m := by
  obtain ⟨i,hi,hc,hp,_⟩ := cofinal b
  exact ⟨i,hi,hp,fun _ hm => hc.price hm⟩


end Width

end QGCT.Consistency
