module

public import QGCT.Deletion.Outvotes
public import QGCT.Deletion.Size

/-!
# A superpolynomial lower-bound criterion on disjoint local checks
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Deletion

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM Prefix

variable {F : Set Word}

def Breach (F : Set Word) (m j : ℕ) :=
  ∃ y ∈ region [j], y.length ≤ m ∧ Detects F y

theorem exposed {j : ℕ} {x : Word} (h : ¬Right F (block j ++ x)) {m : ℕ}
    (hm : (block j).length + x.length ≤ m) : Breach F m j := by
  by_contra hn
  unfold Breach at hn
  push Not at hn
  apply h
  refine in_region hn ?_ (by rwa [List.length_append])
  change Mark [j] (formula (block j ++ x))
  rw [block_parse,Mark]
  exact ⟨by simp [Named,pair],trivial⟩

theorem abundant (h : YonedaAI.UniformGoal) (hp : F ∈ P encBits) (d N : ℕ) :
    ∃ (m : ℕ) (T : Finset ℕ), N ≤ m ∧ (m+1)^d < T.card ∧
      ∀ j ∈ T, Breach F m j := by
  obtain ⟨x,T,hn,hc,ht⟩ := many_wrong h hp (d+1) (max N ((54+16*(d+1))^d))
  obtain ⟨hx,hh⟩ := max_le_iff.mp hn
  refine ⟨horizon x.length (d+1),T,by unfold horizon;omega,(absorbs _ _ (by omega)).trans_lt hc,?_⟩
  intro j hj
  obtain ⟨hk,he⟩ := ht j hj
  exact exposed he (span_charge hk)

def Plentiful (F : Set Word) (d N : ℕ) :=
  ∃ (m : ℕ) (T : Finset ℕ), N ≤ m ∧ (m+1)^d < T.card ∧ ∀ j ∈ T, Breach F m j

theorem multitude :
    YonedaAI.UniformGoal ↔ ∀ F ∈ P encBits, ∀ d N, Plentiful F d N := by
  refine ⟨fun h _ hp d N => abundant h hp d N,?_⟩
  intro h
  apply uniform_sat.mpr
  intro hp
  obtain ⟨_,T,_,ht,hb⟩ := h sat.language hp 0 0
  obtain ⟨j,hj⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) ht)
  obtain ⟨x,_,_,hdet⟩ := hb j hj
  exact detects.mp hdet (correct x)

theorem clear_region (T : Finset ℕ) (E : Finset Word) (h : E.card < T.card) :
    ∃ j ∈ T, ∀ y ∈ region [j], y ∉ E := by
  by_contra! hn
  have hh (j : T) : ∃ y : E, y.val ∈ region [j.val] := by
    obtain ⟨y,hy,he⟩ := hn _ j.property
    exact ⟨⟨y,he⟩,hy⟩
  choose f hf using hh
  have hi : Function.Injective f := by
    intro a b he
    have h1 := hf a
    rw [he] at h1
    have h2 : [a.val] = [b.val] := mark_unique h1 (hf b) rfl
    exact Subtype.ext (List.cons.inj h2).1
  exact h.not_ge (by simpa using Fintype.card_le_of_injective f hi)
end QGCT.Deletion
