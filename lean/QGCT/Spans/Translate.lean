module

public import QGCT.Spans.Selection

/-!
# A weighted set of translates suffices on all rows
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Spans

open Locality Cuts

variable {n m k d : ℕ} {R : Finset (BitString n)}
variable {I : Type*} [Fintype I] {C D : Code n} {g f : BooleanFunction n}

variable {S T : Pool n}

def extras (S : Pool n) (g : BooleanFunction n) (T : Pool n) := S ∪ plus g '' T

theorem extras_cost (P : Fee n) (hs : inputs n ⊆ S) (hg : g ∈ S) (ht : T ⊆ S) :
    P.value (extras S g T) ≤ P.value S + 4*T.ncard := by
  induction T, Set.toFinite T using Set.Finite.induction_on with
  | empty => simp [extras]
  | @insert f T hf ht' ih =>
    have hv := ht (Set.mem_insert _ _)
    have hn : T ⊆ S := (Set.subset_insert f T).trans ht
    have hh : S ⊆ extras S g T := Set.subset_union_left
    have hp := P.pair (hs.trans hh) (hh hg) (hh hv)
    rw [show extras S g (insert f T) = insert (plus g f) (extras S g T) by
      simp only [extras,Set.image_insert_eq,Set.union_insert],
      Set.ncard_insert_of_notMem hf ht',Nat.cast_add,Nat.cast_one]
    linarith [ih hn]

def added (r : Row n) (S : Pool n) (g : BooleanFunction n) (D : Code n) :=
  r.value (extras S g D.words) - r.value S

theorem added_pos (r : Row n) (S : Pool n) (g : BooleanFunction n) (D : Code n) :
    0 ≤ added r S g D := sub_nonneg.mpr (r.mono Set.subset_union_left)

theorem include_excess (r : Row n) (S : Pool n) (g : BooleanFunction n)
    (hd : D.words ⊆ C.words) :
    added r S g C ≤ added r S g D + added r S g C * excess C D r.points := by
  by_cases h : ∀ u ∈ C.words, D.Fits r.points u
  · apply le_add_of_le_of_nonneg _ (mul_nonneg (added_pos _ _ _ _) (excess_pos hd _))
    refine sub_le_sub (covers r ?_) le_rfl
    rintro a (ha|⟨u,hu,rfl⟩)
    · exact ⟨a,Or.inl ha,fun _ _ => rfl⟩
    obtain ⟨v,hv,he⟩ := h u hu
    exact ⟨plus g v,Or.inr ⟨v,hv,rfl⟩,fun x hx => by simp only [plus,he x hx]⟩
  push Not at h
  obtain ⟨u,hu,hn⟩ := h
  exact le_add_of_nonneg_of_le (added_pos _ _ _ _)
    (le_mul_of_one_le_right (added_pos _ _ _ _) (excess_large hd hu hn))

def Room (k : ℕ) (r : Row n) (C : Code n) :=
  count C r.points ≤ 2^k ∨ r.value Set.univ ≤ r.value (base C)

theorem translates_cost (p : Model n I) (hk : ∀ i, Room k (p.row i) C)
    (hs : inputs n ⊆ S) (hg : g ∈ S) (hc : C.words ⊆ S) :
    ∑ i, added (p.row i) S g C ≤ 16 * 2^k := by
  let w (i : I) := added (p.row i) S g C
  have ht (i : I) (hi : 0 < w i) : count C (p.row i).points ≤ 2^k := by
    refine (hk i).resolve_right (fun h => ?_)
    have hu := (p.row i).mono (show base C ⊆ S from Set.union_subset hs hc)
    exact (not_lt.mpr (((p.row i).mono (Set.subset_univ _)).trans (h.trans hu)))
      (sub_pos.mp hi)
  obtain ⟨D,hd,he,hh⟩ := select C (T := fun i => (p.row i).points) ht (w := w)
    (fun i => added_pos _ _ _ _)
  have hu := sum_le_sum (s := univ) fun i _ => include_excess (p.row i) S g hd
  rw [sum_add_distrib] at hu
  have ht : ∑ i, added (p.row i) S g D ≤ 4*D.words.ncard := by
    rw [show (∑ i, added (p.row i) S g D) = (p.fee univ).value (extras S g D.words) -
        (p.fee univ).value S by simp only [added,Model.fee,sum_sub_distrib]]
    exact sub_le_iff_le_add'.mpr (extras_cost (p.fee univ) hs hg (hd.trans hc))
  have hn : (D.words.ncard:ℝ) ≤ (2:ℝ)^(k+1) := by exact_mod_cast he
  rw [pow_succ] at hn
  unfold gap w at hh
  linarith only [hh,hu,ht,hn]

end QGCT.Spans
