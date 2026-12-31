module

public import QGCT.Catalog.SATMenu

/-!
# One rejected SAT word defeats a whole budgeted menu

A candidate can take credit for rejecting a negative instance if it
accepts all positive instances at that length. Under the cost bound
there is a single negative word for which no candidate can take credit.
This applies to arbitrary languages, with no uniformity assumption.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open _root_.Turing Finset

variable {k h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {R : Finset (Name d)}

variable {L : Set (List Bool)} {c : ℕ} {I : Type*} [Fintype I]

def Cheap (L : Set (List Bool)) (m b : ℕ) :=
  ∃ (k : ℕ) (Q : Type) (_ : Finite Q) (M : MultiTapeTM k Bool Q) (T S : ℕ),
    Slice M L m T S ∧ costBits k Q T S * T ≤ b

def Positive (L : Set (List Bool)) (m : ℕ) :=
  ∀ x : List Bool, x.length = m → x ∈ sat.language → x ∈ L

def rejects (d p : ℕ) (L : Set (List Bool)) :=
  univ.filter (fun i : Name d => sample p i i ∉ L)

theorem Cheap.affordable (H : Cheap L m b) (hL : Positive L m)
    (he : span d p = m) : Affordable p b (rejects d p L) := by
  obtain ⟨k,Q,hQ,M,T,S,h,hb⟩ := H
  refine ⟨k,Q,hQ,M,T,S,⟨?_,?_⟩,hb⟩
  · intro i hi
    have hn := (mem_filter.mp hi).2
    simpa [MultiTapeTM.indicator,hn] using h _ ((sample_length p i i).trans he)
  intro i _ j _ hij _
  by_contra hn
  have hx := (sample_length p i j).trans he
  have hy := hL _ hx ((sample_sat p i j).mpr hn)
  have hu := (h _ hx).1.unique hij
  simp [MultiTapeTM.indicator,hy] at hu

def CanReject (L : Set (List Bool)) (m b : ℕ) (x : List Bool) :=
  Cheap L m b ∧ Positive L m ∧ x ∉ L

theorem tests_menu (L : I → Set (List Bool)) (hc : Fintype.card I ≤ 2^c)
    (he : span d p = m)
    (h : ∀ i : Name d, ∃ a, CanReject (L a) m b (sample p i i)) :
    Menu d p c b := by
  let F := univ.filter (fun a => Cheap (L a) m b ∧ Positive (L a) m)
  refine ⟨F.image (fun a => rejects d p (L a)),card_image_le.trans
    (F.card_le_univ.trans hc),?_,?_⟩
  · rintro R hR
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hR
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp ha).2
    exact h₁.affordable h₂ he
  intro i
  obtain ⟨a,h₁,h₂,h₃⟩ := h i
  have ha : a ∈ F := mem_filter.mpr ⟨mem_univ _,h₁,h₂⟩
  exact ⟨_,mem_image_of_mem _ ha,mem_filter.mpr ⟨mem_univ _,h₃⟩⟩

theorem hard_negative (L : I → Set (List Bool)) (hc : Fintype.card I ≤ 2^c)
    (hb : 32*b < (m-219-16*c)^2) :
    ∃ x : List Bool, x.length = m ∧ x ∉ sat.language ∧ ∀ a, ¬ CanReject (L a) m b x := by
  obtain ⟨d,p,he,hn⟩ := no_menu hb
  obtain ⟨i,hi⟩ := not_forall.mp (mt (tests_menu L hc he) hn)
  exact ⟨sample p i i,(sample_length _ _ _).trans he,by simp [sample_sat],
    fun a ha => hi ⟨a,ha⟩⟩

theorem intersection_bound (L : I → Set (List Bool)) (hc : Fintype.card I ≤ 2^c)
    (cheap : ∀ a, Cheap (L a) m b)
    (h : ∀ x : List Bool, x.length = m → (x ∈ sat.language ↔ ∀ a, x ∈ L a)) :
    (m-219-16*c)^2 ≤ 32*b := by
  by_contra! hn
  obtain ⟨x,hx,h₀,h₁⟩ := hard_negative L hc hn
  obtain ⟨a,ha⟩ := not_forall.mp (mt (h x hx).mpr h₀)
  exact h₁ a ⟨cheap a,fun y hy he => (h y hy).mp he a,ha⟩

end QGCT.Catalog.Split
