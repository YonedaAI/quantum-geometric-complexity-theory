module

public import QGCT.Quantum.ConeBoundary

/-!
# Two finite counting estimates for random query sets

Color the inputs with q colors and move color zero to the query side.
Forcing one coordinate to zero records a unique missing coordinate if
all the other coordinates in a set avoid zero. This gives the tail
bound q/|A| without any independence estimates or concentration lemmas.
-/

@[expose] public section

noncomputable section

open Finset Equiv Cslib

namespace QGCT.Quantum.Cone

variable {n q : ℕ} {Ω : Type} [Fintype Ω]

abbrev Sample (Ω : Type) (n q : ℕ) := Ω × (Fin n → Fin q)

def red (x : Sample Ω n q) := univ.filter fun i => (x.2 i).val = 0

def event (Ω : Type) [Fintype Ω] (q : ℕ) (i : Fin n) :=
  univ.filter fun x : Sample Ω n q => i ∈ red x

def avoids (Ω : Type) [Fintype Ω] (q : ℕ) (A : Finset (Fin n)) :=
  univ.filter fun x : Sample Ω n q => Disjoint A (red x)

lemma event_card (i : Fin n) :
    (event Ω q i).card * q ≤ Fintype.card (Sample Ω n q) := by
  let f (x : Sample Ω n q × Fin q) : Sample Ω n q :=
    (x.1.1,Function.update x.1.2 i x.2)
  have h : Set.InjOn f (↑(event Ω q i ×ˢ (univ : Finset (Fin q))) : Set (Sample Ω n q × Fin q)) := by
    rintro ⟨⟨σ,a⟩,u⟩ ha ⟨⟨τ,b⟩,v⟩ hb he
    have ha' : (a i).val = 0 := (mem_filter.mp (mem_filter.mp (mem_product.mp ha).1).2).2
    have hb' : (b i).val = 0 := (mem_filter.mp (mem_filter.mp (mem_product.mp hb).1).2).2
    obtain ⟨hστ,he⟩ := Prod.mk.inj he
    change Function.update a i u = Function.update b i v at he
    have huv : u = v := by simpa using congrFun he i
    have hab : a = b := by
      funext j
      by_cases h : j = i
      · subst j
        exact Fin.ext (ha'.trans hb'.symm)
      simpa [Function.update_of_ne h] using congrFun he j
    exact Prod.ext (Prod.ext hστ hab) huv
  simpa only [card_product,card_univ,Fintype.card_fin] using
    card_le_card_of_injOn f (t := univ) (fun _ _ => mem_univ _) h

lemma avoids_card (hq : 1 ≤ q) (A : Finset (Fin n)) :
    (avoids Ω q A).card * A.card ≤ Fintype.card (Sample Ω n q) * q := by
  let z : Fin q := ⟨0,hq⟩
  let f (x : Sample Ω n q × Fin n) : Sample Ω n q × Fin q :=
    ((x.1.1,Function.update x.1.2 x.2 z), x.1.2 x.2)
  have h : Set.InjOn f (↑(avoids Ω q A ×ˢ A) : Set (Sample Ω n q × Fin n)) := by
    rintro ⟨⟨σ,a⟩,i⟩ ha ⟨⟨τ,b⟩,j⟩ hb he
    obtain ⟨hs,ha'⟩ := Prod.mk.inj he
    obtain ⟨hστ,hu⟩ := Prod.mk.inj hs
    change Function.update a i z = Function.update b j z at hu
    have hij : i = j := by
      by_contra h
      have hv : (b i).val = 0 := by
        have h' : z = b i := by simpa [Function.update_of_ne h] using congrFun hu i
        exact congrArg Fin.val h'.symm
      exact disjoint_left.mp (mem_filter.mp (mem_product.mp hb).1).2 (mem_product.mp ha).2
        (mem_filter.mpr ⟨mem_univ _,hv⟩)
    subst j
    have hab : a = b := by
      funext k
      by_cases h : k = i
      · subst k
        exact ha'
      simpa [Function.update_of_ne h] using congrFun hu k
    exact Prod.ext (Prod.ext hστ hab) rfl
  simpa only [card_product,card_univ,Fintype.card_prod,Fintype.card_fin] using
    card_le_card_of_injOn f (t := univ) (fun _ _ => mem_univ _) h

end QGCT.Quantum.Cone
