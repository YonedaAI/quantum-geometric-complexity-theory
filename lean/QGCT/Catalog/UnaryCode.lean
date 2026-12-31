module

public import QGCT.Catalog.UnaryEndpoints

/-!
# Twelve labels per complementary pair suffice for all discrepancies

Normalize a generator to take value false at the all-zero input. One
nonempty subset of its two signs and a subset of the constants specify
the entire request. There are only twelve choices for these two subsets.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Unary

abbrev Ground (m : ℕ) := {f : BooleanFunction m // f (fun _ => false) = false}

def sign (g : Ground m) (b : Bool) := if b then neg g.val else g.val

@[simp] theorem sign_false (g : Ground m) : sign g false = g.val := rfl
@[simp] theorem sign_true (g : Ground m) : sign g true = neg g.val := rfl

theorem sign_base (g : Ground m) (b : Bool) :
    sign g b (fun _ => false) = b := by cases b <;> simp [neg,g.property]

def normalize (f : BooleanFunction m) : Ground m :=
  ⟨if f (fun _ => false) then neg f else f,by
    cases h : f (fun _ => false) <;> simp [neg,h]⟩

theorem normalize_sign (g : Ground m) (b : Bool) : normalize (sign g b) = g := by
  apply Subtype.ext
  simp only [normalize,sign_base]
  cases b <;> simp

theorem sign_normalize (f : BooleanFunction m) :
    sign (normalize f) (f (fun _ => false)) = f := by
  simp only [sign,normalize]
  cases h : f (fun _ => false) <;> simp

def factor (m : ℕ) : BooleanFunction m ≃ Ground m × Bool where
  toFun f := (normalize f,f (fun _ => false))
  invFun p := sign p.1 p.2
  left_inv := sign_normalize
  right_inv _ := Prod.ext (normalize_sign _ _) (sign_base _ _)

theorem ground_card (m : ℕ) : Fintype.card (Ground m) * 2 = 2^(2^m) := by
  have h := Fintype.card_congr (factor m)
  rw [Fintype.card_prod,Fintype.card_bool] at h
  exact h.symm.trans (Nat.card_eq_fintype_card.symm.trans (function_count _))

abbrev Flags := {U : Set Bool // ¬U = ∅}

theorem flags_card : Fintype.card Flags = 3 := by
  unfold Flags
  rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq,Fintype.card_set,Fintype.card_bool]
  decide

theorem flags_nonempty (U : Flags) : U.val.Nonempty := Set.ne_empty_iff_nonempty.mp U.property

def draw (g : Ground m) (U : Flags) (C : Set Bool) : Pool m :=
  sign g '' U.val ∪ (fun b _ => b) '' C

theorem sign_cone (g : Ground m) (b : Bool) : sign g b ∈ cone g.val := by
  cases b
  · exact cone_self _
  exact cone_neg _

theorem draw_simple (g : Ground m) (U : Flags) (C : Set Bool) : Simple (draw g U C) := by
  refine ⟨g.val,?_⟩
  rintro _ (⟨b,_,rfl⟩|⟨b,_,rfl⟩)
  · exact sign_cone _ _
  exact cone_constant _ _

theorem represent {S : Pool m} (hs : Simple S) (hn : S.Nonempty) :
    ∃ g : Ground m, ∃ U : Flags, ∃ C : Set Bool, draw g U C = S := by
  obtain ⟨f,hf,ha⟩ := hs.anchor hn
  let g := normalize f
  have hg : f ∈ cone g.val := by
    have he := sign_cone g (f (fun _ => false))
    rw [show sign g (f (fun _ => false)) = f from sign_normalize _] at he
    exact he
  let U : Flags := ⟨{b | sign g b ∈ S}, Set.ne_empty_iff_nonempty.mpr
    ⟨f (fun _ => false),by change sign (normalize f) _ ∈ S; rw [sign_normalize]; exact hf⟩⟩
  let C := {b | (fun _ => b) ∈ S}
  refine ⟨g,U,C,Set.Subset.antisymm ?_ ?_⟩
  · rintro _ (⟨b,hb,rfl⟩|⟨b,hb,rfl⟩) <;> exact hb
  intro u hu
  rcases cone_cases (cone_trans (ha hu) hg) with rfl|rfl|⟨b,rfl⟩
  · exact Or.inl ⟨false,hu,rfl⟩
  · exact Or.inl ⟨true,hu,rfl⟩
  exact Or.inr ⟨b,hu,rfl⟩

theorem six_upper (m : ℕ) : Fintype.card (forced m) ≤ 6 * 2^(2^m) := by
  have hs (S : forced m) : S.val.Nonempty := by
    have h : S.val.ncard-1 < height S.val := S.property.2
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn] at h
    simp [height] at h
  choose g U C h using fun S : forced m => represent S.property.1 (hs S)
  let E (S : forced m) := (g S,U S,C S)
  have he : Function.Injective E := by
    intro S T he
    have hx := congrArg (fun p : Ground m × Flags × Set Bool => draw p.1 p.2.1 p.2.2) he
    exact Subtype.ext ((h S).symm.trans (hx.trans (h T)))
  have hc := Fintype.card_le_of_injective E he
  rw [Fintype.card_prod,Fintype.card_prod,flags_card,Fintype.card_set,Fintype.card_bool] at hc
  have := ground_card m
  omega

end Unary

end QGCT.Catalog
