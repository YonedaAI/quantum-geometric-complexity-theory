module

public import QGCT.Gap.PointedBudget

/-!
# Gate inequalities for oriented coverage

At a marked AND or OR output every active change comes from
a changing parent with the wrong base value. At a marked NOT the
input already used a hidden bit.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Pointed

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

open Slices.Support (Uses)

variable {H : Set (Fin n)} {x : BitString n} {a : Bool} {g h : BooleanFunction n} {i j : Fin n}

theorem hits_input (h : Hits H x a (fun z => z j) i) : i = j := by
  obtain ⟨_,_,he⟩ := h
  by_contra hn
  exact he (Function.update_of_ne (Ne.symm hn) _ _)

theorem input_clean (h : Hits H x a (fun z => z j) i) :
    ¬ Special H x a (fun z => z j) := by
  obtain rfl := hits_input h
  rintro (he|⟨k,hk,hu⟩)
  · exact he h.2.1
  have hi := Slices.Support.input_coord hu
  exact h.1 (hi ▸ hk)

theorem covered_inputs (H : Set (Fin n)) (x : BitString n) (a : Bool) :
    covered H x a (inputs n) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro i hi
  obtain ⟨_,⟨j,rfl⟩,he,hc⟩ := mem_covered.mp hi
  rcases hc with hs|⟨k,hk,hu⟩
  · exact input_clean he hs
  exact hk.ne ((hits_input hu).trans (hits_input he).symm)

theorem marked_inputs (H : Set (Fin n)) (x : BitString n) (a : Bool) :
    marked H x a (inputs n) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro f hf
  obtain ⟨⟨j,rfl⟩,he,_,i,hi⟩ := mem_marked.mp hf
  exact input_clean hi (Or.inl he)

theorem constant (S : Pool n) (H : Set (Fin n)) (x : BitString n) (a b : Bool) :
    Budget H x a S (fun _ => b) := by
  apply budget_of_unmarked
  · rintro ⟨_,_,i,hi⟩
    exact hi.2.2 rfl
  intro _ _ _ hi _
  exact (hi.1.2.2 rfl).elim

theorem neg (hf : f ∈ S) (H : Set (Fin n)) (x : BitString n) (a : Bool) :
    Budget H x a S (fun z => !(f z)) := by
  apply unary hf
  · rintro i ⟨hi,hx,he⟩
    exact ⟨hi,hx,fun hu => he (congrArg Bool.not hu)⟩
  rintro ⟨_,⟨i,hi,he⟩,_⟩
  exact .inr ⟨i,hi,Slices.Support.uses_neg he⟩

def Follows (F : Bool → Bool → Bool) := ∀ (a b c d e : Bool),
  F b c ≠ a → F d e ≠ F b c → (b ≠ a ∧ d ≠ b) ∨ (c ≠ a ∧ e ≠ c)

theorem follows_and : Follows Bool.and := by unfold Follows; decide

theorem follows_or : Follows Bool.or := by unfold Follows; decide

theorem binary_op (F : Bool → Bool → Bool) (hF : Follows F) (hi : F a a = a)
    (H : Set (Fin n)) (x : BitString n) (hf : f ∈ S) (hg : g ∈ S) :
    Budget H x a S (fun z => F (f z) (g z)) := by
  apply binary hf hg
  · rintro i ⟨hu,hx,he⟩
    by_cases hh : f (flip x i) = f x
    · exact .inr ⟨hu,hx,fun hv => he (congrArg₂ F hh hv)⟩
    exact .inl ⟨hu,hx,hh⟩
  · rintro (he|⟨i,hj,hu⟩)
    · by_cases hh : f x = a
      · exact .inr (.inl fun h' => he ((congrArg₂ F hh h').trans hi))
      exact .inl (.inl hh)
    rcases Slices.Support.uses_binary F hu with he|he
    · exact .inl (.inr ⟨i,hj,he⟩)
    exact .inr (.inr ⟨i,hj,he⟩)
  rintro ⟨hm,_⟩ i ⟨hu,hx,he⟩
  rcases hF _ _ _ _ _ hm he with ⟨hh,hv⟩|⟨hh,hv⟩
  · exact .inl ⟨.inl hh,hu,hx,hv⟩
  exact .inr ⟨.inl hh,hu,hx,hv⟩

theorem gate (H : Set (Fin n)) (x : BitString n) (a : Bool) (S : Pool n)
    (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n) (hv : ∀ i, v i ∈ S) :
    Budget H x a S (applyGate o v) := by
  cases o with
  | const b => exact constant _ H x a b
  | not => exact neg (hv 0) H x a
  | and => exact binary_op Bool.and follows_and (by simp) H x (hv 0) (hv 1)
  | or => exact binary_op Bool.or follows_or (by simp) H x (hv 0) (hv 1)

end QGCT.Gap.Library.Pointed
