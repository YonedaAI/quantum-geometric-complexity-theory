module

public import QGCT.Gap.DenPeriod

/-!
# Encoding list edge colorings by requested triples

There is one input per vertex and one per color. Request a
disjunction for each edge and each of its permitted colors.
Buying the edge helpers covers all these requests, so a tight
price must exhaust the budget on every edge.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Separate.Lists

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {A F G : Family n} {T : Triple n} {D : Pair n} {w : Triple n → ℕ}

variable {V E : Type} [Fintype E]

abbrev Color := Fin 3

structure Graph (n : ℕ) (V E : Type) where
  left : E → V
  right : E → V
  proper : ∀ e, left e ≠ right e
  simple : ∀ e f, left e = left f → right e = right f → e = f
  directed : ∀ e f, left e = right f → right e ≠ left f
  vertex : V → Fin n
  dye : Color → Fin n
  injective : Function.Injective vertex
  separated : ∀ v c, vertex v ≠ dye c
  distinct : Function.Injective dye
  allowed : E → Color → Prop

namespace Graph

variable (G : Graph n V E) {e f' : E} {c c' : Color} {x : V}

def adjacent (x : V) (e : E) := x = G.left e ∨ x = G.right e

def face (e : E) (c : Color) : Face n :=
  ⟨G.vertex (G.left e),G.vertex (G.right e),G.dye c,
    G.injective.ne (G.proper e),G.separated _ _,G.separated _ _⟩

def request (i : E × Color) := (G.face i.1 i.2).triple

def stem (e : E) : Pair n :=
  ⟨{G.vertex (G.left e),G.vertex (G.right e)},card_pair (G.injective.ne (G.proper e))⟩

def spoke (x : V) (c : Color) : Pair n :=
  ⟨{G.vertex x,G.dye c},card_pair (G.separated _ _)⟩

def family := univ.image G.request |>.filter (fun T => ∃ e c,
  G.allowed e c ∧ T = G.request (e,c))

theorem mem_family : T ∈ G.family ↔ ∃ e c, G.allowed e c ∧ T = G.request (e,c) := by
  refine ⟨fun h => (mem_filter.mp h).2,?_⟩
  rintro ⟨e,c,h,rfl⟩
  exact mem_filter.mpr ⟨mem_image.mpr ⟨_,mem_univ _,rfl⟩,e,c,h,rfl⟩

omit [Fintype E] in
theorem hit_stem (e f : E) (c : Color) :
    Hit (G.request (e,c)) (G.stem f) ↔ e = f := by
  rw [request,Face.side]
  simp only [stem,face,pair_eq (G.injective.ne (G.proper f)),G.separated,
    G.injective.eq_iff,and_false,false_and,or_false]
  constructor
  · rintro (⟨h₁,h₂⟩|⟨h₁,h₂⟩)
    · exact (G.simple f e h₁ h₂).symm
    exact (G.directed f e h₁ h₂).elim
  rintro rfl
  exact .inl ⟨rfl,rfl⟩

omit [Fintype E] in
theorem hit_spoke (e : E) (c : Color) (x : V) (d : Color) :
    Hit (G.request (e,c)) (G.spoke x d) ↔ c = d ∧ G.adjacent x e := by
  rw [request,Face.side]
  simp only [spoke,face,pair_eq (G.separated x d),G.injective.eq_iff,G.distinct.eq_iff,
    G.separated,fun v c => (G.separated v c).symm,adjacent]
  tauto

omit [Fintype E] in
theorem request_injective : Function.Injective G.request := by
  rintro ⟨e,c⟩ ⟨f,d⟩ he
  have hs : Hit (G.request (e,c)) (G.stem e) := (G.hit_stem _ _ _).mpr rfl
  have ht : Hit (G.request (e,c)) (G.spoke (G.left e) c) :=
    (G.hit_spoke _ _ _ _).mpr ⟨rfl,.inl rfl⟩
  rw [he,G.hit_stem] at hs
  rw [he,G.hit_spoke] at ht
  exact Prod.ext hs.symm ht.1.symm

theorem family_eq : G.family =
    (univ.filter fun i : E × Color => G.allowed i.1 i.2).image G.request := by
  ext T
  rw [G.mem_family,mem_image]
  constructor
  · rintro ⟨e,c,h,rfl⟩
    exact ⟨(e,c),mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  rintro ⟨⟨e,c⟩,h,rfl⟩
  exact ⟨e,c,(mem_filter.mp h).2,rfl⟩

theorem family_size : G.family.card ≤ Fintype.card E * 3 := by
  rw [G.family_eq,card_image_of_injective _ G.request_injective]
  exact (card_le_univ _).trans_eq (by simp [Color])

theorem pair_cases (D : Pair n) :
    (∃ e, D = G.stem e) ∨ (∃ x c, D = G.spoke x c) ∨ ∀ T ∈ G.family, ¬ Hit T D := by
  by_cases hh : ∃ T ∈ G.family, Hit T D
  · obtain ⟨T,ht,hd⟩ := hh
    obtain ⟨e,c,_,rfl⟩ := G.mem_family.mp ht
    rcases ((G.face e c).side D).mp hd with he|he|he
    · exact .inl ⟨e,Subtype.ext he⟩
    · exact .inr (.inl ⟨G.left e,c,Subtype.ext he⟩)
    exact .inr (.inl ⟨G.right e,c,Subtype.ext he⟩)
  exact .inr (.inr fun T ht hd => hh ⟨T,ht,hd⟩)

end Graph

end QGCT.Gap.Cover.Separate.Lists
