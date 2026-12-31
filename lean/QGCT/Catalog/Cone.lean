module

public import QGCT.Catalog.Cost

/-!
# The gate closure of a single Boolean wire

With constants available, a single wire generates only itself,
its complement and the two constants. The downward family of all
such pools is closed under every available gate.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Unary

variable {S T : Pool m} {f g u : BooleanFunction m}

def neg (f : BooleanFunction m) : BooleanFunction m := fun x => !f x

def Constant (f : BooleanFunction m) := ∃ b, f = fun _ => b

def cone (f : BooleanFunction m) : Pool m := Set.range (fun a : Bool → Bool => a ∘ f)

def Simple (S : Pool m) := ∃ f, S ⊆ cone f

@[simp] theorem neg_neg (f : BooleanFunction m) : neg (neg f) = f := by
  funext x
  simp [neg]

theorem neg_ne (f : BooleanFunction m) : neg f ≠ f := by
  intro h
  have := congrFun h (fun _ => false)
  simp [neg] at this

theorem neg_constant (f : BooleanFunction m) : Constant (neg f) ↔ Constant f := by
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨!b,by rw [← neg_neg f,hb]; rfl⟩
  rintro ⟨b,rfl⟩
  exact ⟨!b,rfl⟩

theorem cone_self (f : BooleanFunction m) : f ∈ cone f := ⟨id,rfl⟩

theorem cone_neg (f : BooleanFunction m) : neg f ∈ cone f := ⟨Bool.not,rfl⟩

theorem cone_constant (f : BooleanFunction m) (b : Bool) : (fun _ => b) ∈ cone f :=
  ⟨fun _ => b,rfl⟩

theorem cone_cases (h : g ∈ cone f) : g = f ∨ g = neg f ∨ Constant g := by
  obtain ⟨a,rfl⟩ := h
  cases h₀ : a false <;> cases h₁ : a true
  · exact Or.inr (Or.inr ⟨false,by funext x; simp only [Function.comp_apply]; cases f x <;>
      assumption⟩)
  · left
    funext x
    simp only [Function.comp_apply]
    cases f x <;> assumption
  · right
    left
    funext x
    simp only [Function.comp_apply,neg]
    cases f x <;> assumption
  exact Or.inr (Or.inr ⟨true,by funext x; simp only [Function.comp_apply]; cases f x <;>
    assumption⟩)

theorem cone_trans (hu : u ∈ cone g) (hg : g ∈ cone f) : u ∈ cone f := by
  obtain ⟨a,rfl⟩ := hu
  obtain ⟨b,rfl⟩ := hg
  exact ⟨a ∘ b,rfl⟩

theorem cone_reverse (h : g ∈ cone f) (hg : ¬Constant g) : f ∈ cone g := by
  rcases cone_cases h with rfl|rfl|hc
  · exact cone_self _
  · exact ⟨Bool.not,neg_neg f⟩
  exact (hg hc).elim

theorem cone_size (f : BooleanFunction m) : (cone f).ncard ≤ 4 := by
  unfold cone
  rw [← Set.image_univ]
  apply le_trans (Set.ncard_image_le Set.finite_univ)
  simp [Set.ncard_univ,Nat.card_eq_fintype_card]

theorem Simple.size (h : Simple S) : S.ncard ≤ 4 := by
  obtain ⟨f,hf⟩ := h
  exact (Set.ncard_le_ncard hf).trans (cone_size f)

theorem Simple.down (h : Simple T) (hs : S ⊆ T) : Simple S := by
  obtain ⟨f,hf⟩ := h
  exact ⟨f,hs.trans hf⟩

theorem simple_singleton (f : BooleanFunction m) : Simple {f} :=
  ⟨f,Set.singleton_subset_iff.mpr (cone_self _)⟩

theorem cone_step (o : Op) (v : Fin (signature.Arity o) → BooleanFunction m)
    (hv : ∀ i, v i ∈ cone f) : applyGate o v ∈ cone f := by
  have hw : ∀ i, ∃ a : Bool → Bool, a ∘ f = v i := hv
  choose a ha using hw
  refine ⟨fun b => interpretation o (fun i => a i b),?_⟩
  exact congrArg (applyGate o) (show (fun i => a i ∘ f) = v from funext ha)

theorem Simple.step (h : Simple S) (o : Op)
    (v : Fin (signature.Arity o) → BooleanFunction m) (hv : ∀ i, v i ∈ S) :
    Simple (insert (applyGate o v) S) := by
  obtain ⟨f,hf⟩ := h
  exact ⟨f,Set.insert_subset (cone_step o v (fun i => hf (hv i))) hf⟩

/-- From any nonempty simple pool a single chosen member suffices to
obtain every other member by at most one gate. -/
theorem Simple.anchor (h : Simple S) (hs : S.Nonempty) : ∃ f ∈ S, S ⊆ cone f := by
  by_cases he : ∃ g ∈ S, ¬Constant g
  · obtain ⟨g,hg,hc⟩ := he
    obtain ⟨f,hf⟩ := h
    exact ⟨g,hg,fun _ hu => cone_trans (hf hu) (cone_reverse (hf hg) hc)⟩
  obtain ⟨g,hg⟩ := hs
  refine ⟨g,hg,fun u hu => ?_⟩
  have hc : Constant u := by_contra fun hn => he ⟨u,hu,hn⟩
  obtain ⟨b,rfl⟩ := hc
  exact cone_constant _ _

end Unary

end QGCT.Catalog
