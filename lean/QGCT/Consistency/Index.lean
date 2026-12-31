module

public import QGCT.Consistency.FrameScale

/-!
# The original enumeration of polynomial programs

At a single length where the indexed answers have sufficiently
small sequential time-space price, one of the concrete local
equations fails. This conclusion concerns the raw indexed answers,
even if no resource bound at either child was assumed.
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

open QGCT.Catalog.Split

namespace Frame

variable {w : Word} {i l : Name d} {a' : Position d} {R : Finset (Name d)}
  {h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q} {N : MultiTapeNTM k Bool Q}

variable {I : Type*} [Fintype I] {L : I → Set Word} {f : Word → Bool} {E : Finset Word}

def Defect (f : Word → Bool) (m : ℕ) (x y z : Word) :=
  conflict x y z (f x) (f y) (f z) = true ∧
  ((x.length = m ∧ y.length = m-26 ∧ z.length = m-26 ∧
      Deletion.Split x y z ∧ y ≠ z ∧ Thin y ∧ Thin z) ∨
    (x.length = m-26 ∧ y = x ∧ z = x ∧ Thin x)) ∧
  ∀ w ∈ [x,y,z], encCNF (formula w) = w ∧ ∀ C ∈ formula w, C ≠ [] ∧ C.length ≤ 2

theorem Scene.defect (H : Scene m d p) (hf : Failing f E p i l) :
    ∃ x y z, Defect f m x y z ∧ x ∉ E ∧ y ∉ E ∧ z ∉ E := by
  obtain ⟨ht,h₁,h₂⟩ := H.sizes i l
  have hu (x : Word) (hx : x ∈ block p i l) (he : x.length = m-26) (hc : Thin x)
      (hn : f x ≠ leaf x) : ∃ x y z, Defect f m x y z ∧ x ∉ E ∧ y ∉ E ∧ z ∉ E := by
    refine ⟨x,x,x,⟨(conflict_iff f _ _ _).mpr (Or.inl
      ⟨rfl,rfl,hc,fun h => hn (Bool.eq_iff_iff.mpr h)⟩),Or.inr ⟨he,rfl,rfl,hc⟩,?_⟩,
      hf.free _ hx,hf.free _ hx,hf.free _ hx⟩
    intro w hw
    simp at hw
    subst w
    exact block_width hx
  by_cases hy : f (entry yes p i l) = leaf (entry yes p i l)
  · by_cases hz : f (entry no p i l) = leaf (entry no p i l)
    · exact ⟨entry top p i l,entry yes p i l,entry no p i l,
        ⟨by rw [hy,hz]; exact hf.calibrated,
          Or.inl ⟨ht,h₁,h₂,pair p i l,siblings p i l,yes_thin p i l,no_thin p i l⟩,
          fun _ hw => block_width (i := i) (l := l) (p := p) hw⟩,
        hf.free _ (by simp [block]),hf.free _ (by simp [block]),hf.free _ (by simp [block])⟩
    exact hu _ (by simp [block]) h₂ (no_thin p i l) hz
  exact hu _ (by simp [block]) h₁ (yes_thin p i l) hy

theorem Scene.single (H : Scene m d p) (B : Budget {w | f w = true} m b)
    (hb : 32*b < (m-299)^2) : ∃ x y z, Defect f m x y z := by
  let L (_ : Unit) := {w | f w = true}
  have hu := H.common (L := L) (fun _ => B) (c := 0) (r := 0) (by simp) (by simpa) ∅
  obtain ⟨V,hv,ht⟩ := hu
  simp at hv
  obtain ⟨l,hl⟩ := hv
  have hr : Reports L ∅ p l f := ⟨f,selector (a := ()) (fun _ => Iff.rfl),fun _ _ => rfl⟩
  obtain ⟨_,hf⟩ := ht l hl f hr
  obtain ⟨x,y,z,hh,_⟩ := H.defect hf
  exact ⟨x,y,z,hh⟩

open Cslib.Complexity.UniformDiagonalization

theorem indexed (a : ℕ) (hm : 315 ≤ m)
    (hb : 32*price (Uniform.Search.base a) m < (m-299)^2) :
    ∃ x y z : Word, Defect (fun w => pIndexed (a,w)) m x y z := by
  obtain ⟨d,p,H⟩ := every_length hm
  exact H.single (Or.inl (price_le.mp le_rfl)) hb

theorem raw_indexed (a : ℕ) (hm : 315 ≤ m)
    (hb : 32*price (Uniform.Search.base a) m < (m-299)^2) :
    ∃ x y z : Word, conflict x y z (pIndexed (a,x)) (pIndexed (a,y)) (pIndexed (a,z)) = true ∧
      (x.length = m ∨ x.length = m-26) ∧ y.length = m-26 ∧ z.length = m-26 := by
  obtain ⟨x,y,z,h,h₀,_⟩ := indexed a hm hb
  refine ⟨x,y,z,h,?_⟩
  rcases h₀ with ⟨hx,hy,hz,_⟩|⟨hx,rfl,rfl,_⟩
  · exact ⟨Or.inl hx,hy,hz⟩
  exact ⟨Or.inr hx,hx,hx⟩


end Frame

end QGCT.Consistency
