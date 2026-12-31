module

public import QGCT.Triples.Slice
public import QGCT.Triples.Tags

/-!
# A common answer and a common direction for all members
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Triples

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Deletion QGCT.Consistency
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Consistency.Width
open QGCT.Cycles.CloudGeometry (Edge)
variable {d n k r : ℕ} {f : Word → Bool} {F : Set Word} {x y z : Word}

variable (A : Test) {φ : Formula} {a : ℕ}

theorem extract_slice (h : φ.IsExactThreeDistinct)
    (hb : 2*quota a d (size φ)+1 < 2^size φ)
    (he : ¬(vote A f a d φ = true ↔ φ.Satisfiable)) :
    ∃ S : Finset ℕ, 4*budget a d (size φ) < S.card ∧ Nonempty (Slice A f φ S) := by
  let B := budget a d (size φ)
  obtain ⟨R,hr,hh⟩ := err_tags A he
  change 16*B < R.card at hr
  obtain ⟨b,T,ht,hn,hl⟩ := half (show 2*(8*B) < R.card by omega)
    (fun i => f (A.word φ i false false))
  obtain ⟨c,S,hs,hm,hu⟩ := half (show 2*(4*B) < T.card by omega)
    (fun i => f (A.word φ i true true))
  have ha := hs.trans ht
  have hx (i : ℕ) (hi : i ∈ S) := ((hh i (ha hi)).1).trans hb
  have hz (i : ℕ) (hi : i ∈ S) := hl i (hs hi)
  refine ⟨S,hm,?_⟩
  by_cases hp : φ.Satisfiable
  · exact ⟨(true,false),(false,false),b,fun i => (A.middle φ i).mpr hp,A.low φ,.inl ⟨rfl,rfl⟩,
      fun i hi => ((hh i (ha hi)).2.mpr hp).trans (hz i hi),hz,hx⟩
  by_cases hc : b = c
  · exact ⟨(true,true),(false,false),c,A.high h,A.low φ,.inr (.inr ⟨rfl,rfl⟩),hu,
      fun i hi => (hz i hi).trans hc,hx⟩
  refine ⟨(true,true),(true,false),c,A.high h,fun i => mt (A.middle φ i).mp hp,.inr (.inl ⟨rfl,rfl⟩),
    hu,fun i hi => ?_,hx⟩
  have hne := mt (hh i (ha hi)).2.mp hp
  rw [hz i hi] at hne
  change f (A.word φ i true false) = c
  exact (show ∀ x y z : Bool, x ≠ y → y ≠ z → x = z by decide) _ b c hne hc

open Filter

theorem abundant (hg : YonedaAI.UniformGoal)
    (hf : ComputableInPolyTime f encBits encBool) (a d N : ℕ) :
    ∃ φ : Formula, φ.IsExactThreeDistinct ∧ N ≤ size φ ∧
      ∃ S : Finset ℕ, 4*(a*(span φ + 1)^d + 1) < S.card ∧ Nonempty (Slice A f φ S) := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (quota_bound a d)
  obtain ⟨φ,hφ,h,he⟩ := escape hg (vote_time A hf a d) (max M N)
  obtain ⟨S,hs,hc⟩ := extract_slice A h (hM _ (by omega)) he
  exact ⟨φ,h,by omega,S,lt_of_le_of_lt (Nat.mul_le_mul_left 4 (Nat.add_le_add_right
    (Nat.mul_le_mul_left a (Nat.pow_le_pow_left (Nat.add_le_add_right (span_upper φ) 1) d)) 1))
    hs,hc⟩
end QGCT.Triples
