module

public import QGCT.Consistency.Classes

/-!
# Many executable failures for subthreshold reports

A common set of tags defeats every such report, even allowing
a different circuit at every tag. At shorter lengths only the
reported answers matter. All the words in each resulting test
retain their tag, and tests on different tags are disjoint.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Fragment

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Finset
open _root_.Turing _root_.Turing.MultiTapeTM
open QGCT.Prefix
open QGCT.Deletion
open QGCT.Consistency.Locks
open QGCT.Consistency.Locks.Window

variable {n m p q d r i j k : ℕ} {a b c e : Bool} {x y z : Word}

open QGCT.Consistency.Pruning Cslib.Circuits Cslib.Circuits.Boolean

variable {f : Word → Bool} {B : Finset (Fin n)} {u w : BitString n} {l h : Fin n}


variable {tag : BitString r} {F G : Set Word} {E : Finset Word}

theorem Limited.congr (h : Limited F tag n)
    (he : ∀ x, InClass tag x → x.length = n → (x ∈ F ↔ x ∈ G)) : Limited G tag n := by
  obtain ⟨f,hf,h⟩ := h
  exact ⟨f,hf,fun x y hx hy ha hb hh =>
    (he x hx ha).symm.trans ((h x y hx hy ha hb hh).trans (he y hy hb))⟩

theorem Clash.clean (h : Clash F tag n x y z) (hu : untouched E tag) :
    x ∉ E ∧ y ∉ E ∧ z ∉ E ∧ Outside F E x := by
  have hx := hu _ h.first
  have hy := hu _ h.second
  have hz := hu _ h.third
  refine ⟨hx,hy,hz,hx,?_⟩
  rcases h.fails with ⟨_,_,ha,hb⟩|⟨hs,hf⟩
  · exact Or.inl ⟨ha,hb⟩
  exact Or.inr ⟨y,z,hs,hy,hz,hf⟩

def Edges (F G : Set Word) (tag : BitString r) (E : Finset Word) (n : ℕ) :=
  ∀ x : Word, InClass tag x → x.length = n → x ∉ E → (x ∈ F ↔ x ∈ G)

theorem robust (r n : ℕ) (E : Finset Word) :
    ∃ V : Finset (BitString r), 2^r ≤ V.card+E.card ∧
      ∀ tag ∈ V, ∀ F G, Limited F tag n → Edges F G tag E n →
        ∃ x y z, Clash G tag n x y z ∧ x ∉ E ∧ y ∉ E ∧ z ∉ E ∧ Outside G E x := by
  refine ⟨free E r,count E r,?_⟩
  intro tag ht F G h hg
  have hu := (mem_filter.mp ht).2
  obtain ⟨x,y,z,hc⟩ := (h.congr (G := G) (fun x hx hℓ => hg x hx hℓ (hu x hx))).failure
  exact ⟨x,y,z,hc,hc.clean hu⟩

theorem simultaneous (n : ℕ) (E : Finset Word) :
    ∃ V : Finset (BitString (amount n)), 2^(amount n) ≤ V.card+E.card ∧
      ∀ tag ∈ V, ∀ f g : Word → Bool, Centered.excess (Master.language f) n < target n →
        (∀ x, InClass tag x → x.length = n → x ∉ E → g x = f x) →
        ∃ x y z, Clash (Master.language g) tag n x y z ∧ x ∉ E ∧ y ∉ E ∧ z ∉ E ∧
          conflict x y z (g x) (g y) (g z) = true := by
  obtain ⟨V,hv,h⟩ := robust (amount n) n E
  refine ⟨V,hv,?_⟩
  intro tag ht f g hf he
  obtain ⟨x,y,z,hc,hx,hy,hz,_⟩ := h tag ht _ (Master.language g)
      (limited (hf.trans_le (margin n)) tag) (by
    intro x hx hℓ hn
    change f x = true ↔ g x = true
    rw [he _ hx hℓ hn])
  exact ⟨x,y,z,hc,hx,hy,hz,hc.run⟩

open Cslib.Complexity.UniformDiagonalization

theorem indexed (n : ℕ) (E : Finset Word) :
    ∃ V : Finset (BitString (amount n)), 2^(amount n) ≤ V.card+E.card ∧
      ∀ tag ∈ V, ∀ i, Centered.excess (Uniform.Search.base i) n < target n →
        ∃ x y z, Clash (Uniform.Search.base i) tag n x y z ∧ x ∉ E ∧ y ∉ E ∧ z ∉ E ∧
          conflict x y z (pIndexed (i,x)) (pIndexed (i,y)) (pIndexed (i,z)) = true := by
  obtain ⟨V,hv,h⟩ := simultaneous n E
  exact ⟨V,hv,fun tag ht i hi =>
    h tag ht (fun w => pIndexed (i,w)) (fun w => pIndexed (i,w)) hi (by simp)⟩

theorem one_index (i n : ℕ) (hf : Centered.excess (Uniform.Search.base i) n < floor n) :
    ∃ x y z, x.length ≤ n ∧ y.length ≤ n ∧ z.length ≤ n ∧
      ((Thin x ∧ y = x ∧ z = x) ∨ Front x y z) ∧
      conflict x y z (pIndexed (i,x)) (pIndexed (i,y)) (pIndexed (i,z)) = true := by
  let tag : BitString 0 := fun _ => false
  let g (w : Word) := pIndexed (i,w)
  have he : Centered.excess (Master.language g) n < floor (n-extent 0) := by
    rw [extent,zero_mul,Nat.sub_zero]
    exact hf
  obtain ⟨x,y,z,hc⟩ := (limited he tag).failure
  obtain ⟨_,hx,_,hy,_,hz⟩ := hc.lengths
  exact ⟨x,y,z,hx,hy,hz,hc.shape,hc.run⟩

end QGCT.Consistency.Fragment
