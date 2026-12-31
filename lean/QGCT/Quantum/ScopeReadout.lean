module

public import QGCT.Quantum.ScopePins
public import QGCT.Quantum.ScopeCount

/-!
# Counting locally isolated one-bit signals

Each designated input has an ordered one-bit signal. Only its own
small set of pins needs to be imposed to keep earlier signals fixed.
Two inputs sharing a signal are tested using their joint pins. A
third, later input supplies an address. No global simultaneous
independence of all signals is assumed.
-/

@[expose] public section

noncomputable section

open Finset Equiv Cslib QGCT.BooleanSemantics QGCT.Quantum.Switch

namespace QGCT.Quantum.Scope

variable {β : Type*} [LinearOrder β] {n m k w : ℕ}

def Fixed (x z : BitString n) (S : Finset (Fin n)) : Prop :=
  ∀ i ∈ S, x i = z i

def Varies (x y : BitString n) (S : Finset (Fin n)) : Prop :=
  ∀ i ∉ S, x i = y i

structure Readout (f : BooleanFunction n) (L : Finset (Fin n)) (r : Fin n → β)
    (A : Fin n → Finset (Fin n)) (z : BitString n) (v : β → BitString n → Bool) : Prop where
  before : ∀ i ∈ L, ∀ g < r i, ∀ x y, Varies x y {i} → Fixed x z (A i \ {i}) → v g x = v g y
  through : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → r i = r j →
    ∀ x y, Varies x y {i,j} → Fixed x z ((A i ∪ A j) \ {i,j}) →
      v (r i) x = v (r i) y → f x = f y

section Pinning

variable {f : BooleanFunction n} {L : Finset (Fin n)} {r : Fin n → β}
    {A : Fin n → Finset (Fin n)} {z : BitString n} {v : β → BitString n → Bool}

theorem Readout.no_test (h : Readout f L r A z v) {i j l : Fin n}
    (hi : i ∈ L) (hj : j ∈ L) (hl : l ∈ L) (hij : i ≠ j) (he : r i = r j) (ht : r i < r l)
    (hi₁ : i ∉ A l) (hi₂ : l ∉ A i) (hj₁ : j ∉ A l) (hj₂ : l ∉ A j)
    (H : ThreeRows f i j l (pins A i j l) z) : False := by
  let R := pins A i j l
  have hiR : i ∉ R := by simp [R,pins]
  have hjR : j ∉ R := by simp [R,pins]
  have hlR : l ∉ R := by simp [R,pins]
  have hleft : (A i ∪ A j) \ {i,j} ⊆ R := by
    intro p hp
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
    refine mem_sdiff.mpr ⟨mem_union_left _ ha,?_⟩
    have hpl : p ≠ l := fun e => (notMem_union.mpr ⟨hi₂,hj₂⟩) (e ▸ ha)
    simpa [hpl] using hb
  have hright : A l \ {l} ⊆ R := by
    intro p hp
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
    refine mem_sdiff.mpr ⟨mem_union_right _ ha,?_⟩
    simpa [ne_of_mem_of_not_mem ha hi₁,ne_of_mem_of_not_mem ha hj₁] using hb
  refine H.no_compression hiR hjR hlR (fun x => v (r i) (mix R z x)) ?_ ?_
  · intro x y hxy
    apply h.before l hl _ ht
    · intro p hp
      simp [mix,hxy p (by simpa using hp)]
    intro p hp
    simp [mix,hright hp]
  intro x y hxy hz hv
  have hx : mix R z x = x := by
    funext p
    by_cases hp : p ∈ R
    · simp [mix,hp,hz p hp]
    simp [mix,hp]
  have hy : mix R z y = y := by
    funext p
    by_cases hp : p ∈ R
    · have heq := hxy p (ne_of_mem_of_not_mem hp hiR) (ne_of_mem_of_not_mem hp hjR)
      simp [mix,hp,← heq,hz p hp]
    simp [mix,hp]
  rw [hx,hy] at hv
  refine h.through i hi j hj hij he x y ?_ (fun _ hp => hz _ (hleft hp)) hv
  intro p hp
  simp only [mem_insert,mem_singleton,not_or] at hp
  exact hxy p hp.1 hp.2

end Pinning

lemma not_prescribed {A : Fin (m*m) → Finset (Fin (m*m))} {i j}
    (h : i ∉ forbidden A j) : i ∉ A j := by
  obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective i
  intro hi
  exact (misses h).1 (incident (mem_insert_of_mem hi)).1

theorem readout_bound {L : Finset (Fin (m*m))} {r : Fin (m*m) → β}
    {A : Fin (m*m) → Finset (Fin (m*m))} {z : BitString (m*m)}
    {v : β → BitString (m*m) → Bool}
    (h : Readout (directedHamiltonian m) L r A z v)
    (hL : L ⊆ arcInputs m) (hm : 12*k+24 ≤ m)
    (hc : ∀ i ∈ L, (A i).card ≤ k) (hw : ∀ i ∈ L, (ties L r i).card ≤ w) :
    L.card ≤ (L.image r).card + (8*(4*(k+1)*m)+w) := by
  apply collision_bound L r (forbidden A) (fun i hi => forbidden_card A i (hc i hi)) hw
  intro l hl i hi j hj he
  obtain ⟨hi',hi₀⟩ := mem_sdiff.mp hi
  obtain ⟨hj',hj₀⟩ := mem_sdiff.mp hj
  obtain ⟨hi,hlt⟩ := mem_filter.mp hi'
  obtain ⟨hj,_⟩ := mem_filter.mp hj'
  have hi₁ : i ∉ forbidden A l := fun h' => hi₀ (mem_filter.mpr ⟨hi,Or.inl h'⟩)
  have hi₂ : l ∉ forbidden A i := fun h' => hi₀ (mem_filter.mpr ⟨hi,Or.inr h'⟩)
  have hj₁ : j ∉ forbidden A l := fun h' => hj₀ (mem_filter.mpr ⟨hj,Or.inl h'⟩)
  have hj₂ : l ∉ forbidden A j := fun h' => hj₀ (mem_filter.mpr ⟨hj,Or.inr h'⟩)
  by_contra hij
  exact h.no_test hi hj hl hij he hlt (not_prescribed hi₁) (not_prescribed hi₂)
    (not_prescribed hj₁) (not_prescribed hj₂)
    (test A hm (hL hi) (hL hj) (hL hl) hij (hc i hi) (hc j hj) (hc l hl) hi₁ hi₂ hj₁ hj₂ z)

end QGCT.Quantum.Scope
