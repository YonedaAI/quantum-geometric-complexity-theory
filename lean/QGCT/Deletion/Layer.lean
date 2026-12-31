module

public import QGCT.Deletion.Abundance
public import Mathlib.Combinatorics.Pigeonhole

/-!
# Many independent contradictions with parent words of one length
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Deletion

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM Prefix

variable {F : Set Word} {n : ℕ} {T : Finset ℕ}

def Layer (F : Set Word) (n : ℕ) (T : Finset ℕ) :=
  ∀ j ∈ T, ∃ y ∈ region [j], y.length = n ∧ Detects F y

theorem Layer.upper (h : Layer F n T) : T.card ≤ 2^n := by
  have hv (j : T) : ∃ u : Fin n → Bool, List.ofFn u ∈ region [j.val] := by
    obtain ⟨y,hy,he,_⟩ := h j j.property
    have hh : ∀ k, y.length = k → ∃ u : Fin k → Bool, List.ofFn u = y := by
      rintro _ rfl
      exact ⟨y.get,List.ofFn_get _⟩
    obtain ⟨u,hu⟩ := hh _ he
    exact ⟨u,hu.symm ▸ hy⟩
  choose f hf using hv
  have hi : Function.Injective f := by
    intro a b he
    have hh := hf a
    rw [he] at hh
    have heq : [a.val] = [b.val] := mark_unique hh (hf b) rfl
    exact Subtype.ext (List.cons.inj heq).1
  simpa using Fintype.card_le_of_injective f hi

theorem large_layer (h : YonedaAI.UniformGoal) (hp : F ∈ P encBits) (d N : ℕ) :
    ∃ (n : ℕ) (S : Finset ℕ), N ≤ n ∧ (n+1)^d < S.card ∧ Layer F n S := by
  obtain ⟨m,T,hm,ht,he⟩ := abundant h hp (d+2) (2^N)
  unfold Breach at he
  choose! f hf hg using he
  let g (j : ℕ) := (f j).length
  have ha (j : ℕ) (hj : j ∈ T) : g j ∈ Finset.range (m+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (hg j hj).1)
  have hb : (Finset.range (m+1)).card * (m+1)^(d+1) < T.card := by
    rw [card_range,mul_comm,←pow_succ]
    exact ht
  obtain ⟨n,hne,hs⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to ha hb
  let S := T.filter (fun j => g j = n)
  have hl : Layer F n S := by
    intro j hj
    obtain ⟨hj,hh⟩ := mem_filter.mp hj
    exact ⟨f j,hf j hj,hh,(hg j hj).2⟩
  have hN : N ≤ n := by
    by_contra! hsmall
    have he : S.card ≤ 2^N := hl.upper.trans (Nat.pow_le_pow_right (by decide) hsmall.le)
    have h1 : m+1 ≤ (m+1)^(d+1) := Nat.le_self_pow (by omega) _
    exact (not_lt_of_ge (he.trans (hm.trans ((Nat.le_succ m).trans h1)))) hs
  refine ⟨n,S,hN,lt_of_le_of_lt ?_ hs,hl⟩
  exact (Nat.pow_le_pow_left (Nat.succ_le_of_lt (mem_range.mp hne)) _).trans
    (Nat.pow_le_pow_right (by omega) (by omega))
end QGCT.Deletion
