module

public import QGCT.Deletion.Layer

/-!
# A common shape and three observations per local certificate
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Deletion

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM Prefix

variable {F G : Set Word} {T : Finset ℕ} {n r s : ℕ} {x y z : Word}

/-- A one-point check repeats the same word three times. -/
def Fails (F : Set Word) (x y z : Word) :=
  (y = x ∧ z = x ∧ Thin x ∧ ¬(x ∈ F ↔ leaf x = true)) ∨
  (Split x y z ∧ ¬(x ∈ F ↔ y ∈ F ∨ z ∈ F))

theorem Fails.detect (h : Fails F x y z) : Detects F x := by
  rcases h with ⟨_,_,ht,he⟩|hs
  · exact Or.inl ⟨ht,he⟩
  exact Or.inr ⟨y,z,hs⟩

theorem Fails.regions {a : List ℕ} (h : Fails F x y z) (hx : x ∈ region a) :
    y ∈ region a ∧ z ∈ region a := by
  rcases h with ⟨rfl,rfl,_⟩|⟨hs,_⟩
  · exact ⟨hx,hx⟩
  exact hs.region hx

theorem Fails.lengths (h : Fails F x y z) : y.length ≤ x.length ∧ z.length ≤ x.length := by
  rcases h with ⟨rfl,rfl,_⟩|⟨hs,_⟩
  · exact ⟨le_rfl,le_rfl⟩
  exact ⟨hs.1.length.le,hs.2.1.length.le⟩

theorem Fails.congr (h : Fails F x y z) (hx : x ∈ F ↔ x ∈ G)
    (hy : y ∈ F ↔ y ∈ G) (hz : z ∈ F ↔ z ∈ G) : Fails G x y z := by
  simpa only [Fails,←hx,←hy,←hz] using h

theorem detected : Detects F x ↔ ∃ y z, Fails F x y z := by
  constructor
  · rintro (⟨ht,he⟩|⟨y,z,hs⟩)
    · exact ⟨x,x,Or.inl ⟨rfl,rfl,ht,he⟩⟩
    exact ⟨y,z,Or.inr hs⟩
  rintro ⟨y,z,h⟩
  exact h.detect

def Parallel (F : Set Word) (n r s : ℕ) (T : Finset ℕ) :=
  ∀ j ∈ T, ∃ x y z : Word, x ∈ region [j] ∧ x.length = n ∧ y.length = r ∧
    z.length = s ∧ Fails F x y z

theorem Layer.triples (h : Layer F n T) {b : ℕ} (hb : (n+1)^2*b < T.card) :
    ∃ (r s : ℕ) (U : Finset ℕ), r ≤ n ∧ s ≤ n ∧ b < U.card ∧ Parallel F n r s U := by
  have he (j : ℕ) (hj : j ∈ T) :
      ∃ x y z : Word, x ∈ region [j] ∧ x.length = n ∧ Fails F x y z := by
    obtain ⟨x,hx,hn,hd⟩ := h _ hj
    obtain ⟨y,z,hf⟩ := detected.mp hd
    exact ⟨x,y,z,hx,hn,hf⟩
  choose! x y z hx using he
  let g (j : ℕ) := ((y j).length,(z j).length)
  let P := range (n+1) ×ˢ range (n+1)
  have hg (j : ℕ) (hj : j ∈ T) : g j ∈ P := by
    obtain ⟨_,hn,hf⟩ := hx j hj
    have hl := hf.lengths
    simp only [P,g,mem_product,mem_range]
    omega
  have hp : P.card * b < T.card := by simpa [P,pow_two] using hb
  obtain ⟨⟨r,s⟩,hm,hs⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hg hp
  simp only [P,mem_product,mem_range,Nat.lt_succ_iff] at hm
  refine ⟨r,s,_,hm.1,hm.2,hs,?_⟩
  intro j hj
  obtain ⟨hj,hv⟩ := mem_filter.mp hj
  obtain ⟨h1,h2,h3⟩ := hx j hj
  exact ⟨x j,y j,z j,h1,h2,(Prod.mk.inj hv).1,(Prod.mk.inj hv).2,h3⟩
end QGCT.Deletion
