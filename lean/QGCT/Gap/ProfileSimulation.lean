module

public import QGCT.Gap.LocalMajority

/-!
# Simulating a whole profile trace by ordinary shared circuits

The pool retains one explicit generator per gate. When two times the
number of generators stays below 2^d, each implicit use of the closure
is replaced by a majority on the explicit wires. Every paid gate needs
at most two such reconstructions, plus one per requested output.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n d s k : ℕ} {S T : Pool n} {f : BooleanFunction n}

def stepCost (n d : ℕ) : ℕ := 2 * voteCost n d + 1

theorem recover_collection (T : Finset (BooleanFunction n)) (ht : (T : Pool n) ⊆ hull d S)
    (hs : 2*S.toFinset.card ≤ 2^d) :
    poolCost ((T : Pool n) ∪ S) ≤ poolCost S + T.card * voteCost n d := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert g T hg ih =>
    have ht' : (T : Pool n) ⊆ hull d S := fun _ hh => ht (mem_insert_of_mem hh)
    have hu := recover_insert (ht (mem_insert_self g T)) hs
      (Set.subset_union_right (s := (T : Pool n)))
    rw [coe_insert,Set.insert_union,card_insert_of_notMem hg,Nat.succ_mul]
    have hh := ih ht'
    omega

theorem recover_gate (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n)
    (hv : ∀ i, v i ∈ hull d S) (hs : 2*S.toFinset.card ≤ 2^d) :
    poolCost (insert (applyGate o v) S) ≤ poolCost S + stepCost n d := by
  let T := univ.image v
  have ht : (T : Pool n) ⊆ hull d S := by
    intro f hf
    obtain ⟨i,_,rfl⟩ := mem_image.mp hf
    exact hv i
  have hh := recover_collection T ht hs
  have hc : T.card ≤ 2 :=
    card_image_le.trans (by
      rw [card_univ,Fintype.card_fin]
      cases o <;> first | exact Nat.zero_le _ | exact le_rfl | exact Nat.le_succ _)
  have hu := Nat.mul_le_mul_right (voteCost n d) hc
  have hm : poolCost (insert (applyGate o v) S) ≤ poolCost ((T : Pool n) ∪ S) + 1 :=
    ((optimalPrice n).mono (Set.insert_subset_insert Set.subset_union_right)).trans
      ((optimalPrice n).step _ o v (fun i => Or.inl (mem_image_of_mem _ (mem_univ i))))
  unfold stepCost
  omega

theorem Trace.simulation (h : Trace d S s) (hs : 2*(n+s) ≤ 2^d) :
    poolCost S ≤ s * stepCost n d := by
  induction h with
  | start =>
    rw [zero_mul]
    exact (optimalPrice n).free.le
  | @gate U t hh o v hv ih =>
    have hc := hh.card
    have he := recover_gate o v hv (by omega)
    rw [Nat.succ_mul]
    exact he.trans (Nat.add_le_add_right (ih (by omega)) _)

theorem simulate_pool (S : Pool n) (hs : 2*(n+profileCost d S) ≤ 2^d) :
    poolCost S ≤ profileCost d S * stepCost n d + S.toFinset.card * voteCost n d := by
  obtain ⟨U,ht,hu⟩ := profileCost_spec d S
  have hc := ht.card
  have hm := recover_collection S.toFinset (S := U) (d := d)
    (by simpa using hu) (by omega)
  rw [Set.coe_toFinset] at hm
  exact ((optimalPrice n).mono Set.subset_union_left).trans
    (hm.trans (Nat.add_le_add_right (ht.simulation hs) _))

theorem simulate_singleton (f : BooleanFunction n) (hs : 2*(n+profileCost d {f}) ≤ 2^d) :
    complexity interpretation (single f) ≤ profileCost d {f} * stepCost n d + voteCost n d := by
  rw [← optimalPrice_singleton]
  change poolCost {f} ≤ _
  simpa using simulate_pool {f} hs

def libraryFactor (n d : ℕ) := (d*(n+1)+1)*(2 + Masking.evalCost n d)

theorem profile_bounds (f : BooleanFunction n) (d : ℕ) (hn : 0 < n) :
    let C := complexity interpretation (single f)
    let L := profileCost d {f}
    L ≤ min C (2^d * libraryFactor n d) ∧
      min C (2^d) ≤ (L+1) * (stepCost n d + 2*n) := by
  dsimp only
  constructor
  · apply le_min
    · exact (profile_ordinary d _).trans (optimalPrice_singleton f).le
    · simpa only [libraryCost,librarySize,libraryFactor,mul_assoc] using profile_ceiling d {f} hn
  by_cases hh : 2*(n+profileCost d {f}) ≤ 2^d
  · apply (min_le_left _ _).trans
    apply (simulate_singleton f hh).trans
    rw [Nat.succ_mul,mul_add]
    unfold stepCost
    omega
  apply (min_le_right _ _).trans
  rw [Nat.succ_mul,mul_add]
  have h₀ : 1 ≤ n := hn
  have h₁ := Nat.mul_le_mul_left (profileCost d {f} * 2) h₀
  rw [Nat.mul_one,Nat.mul_assoc] at h₁
  omega

end QGCT.Gap.Slices
