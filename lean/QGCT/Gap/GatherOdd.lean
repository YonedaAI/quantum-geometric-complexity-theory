module

public import QGCT.Gap.GatherPaths

/-!
# An extra rank for odd batch sizes

A single rank misses just the first low-side jump. The common pool
retains this jump, so their union recovers the target. Their
intersection still separates stages two and above into groups of
at most four. Two negations therefore suffice to finish it.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.ManyCopies

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {q k m : ℕ} {x y : Input q}

def extra (x : Input q) :=
  if side x then 48*q-2-index x else index x-1

theorem extra_order (hq : 0 < q) (h : x ≤ y) :
    extra x ≤ extra y ∧ (extra x = extra y →
      side x = side y ∧ trim (index x) = trim (index y) ∧
      (fixed (index x) = fixed (index y) → index x = index y)) := by
  have hx' := index_le x
  have hy' := index_le y
  rcases index_order h with ⟨hx,hy,he⟩ | ⟨hx,hy,he⟩ | ⟨hx,hy,he⟩
  · simp only [extra,hx,hy,Bool.false_eq_true,ite_false,true_and]
    refine ⟨Nat.sub_le_sub_right he _,?_⟩
    intro hh
    unfold trim fixed odds
    split_ifs <;> omega
  · simp only [extra,hx,hy,ite_true,true_and]
    refine ⟨Nat.sub_le_sub_left he _,?_⟩
    intro hh
    simp [show index x = index y by omega]
  have hl : extra x < extra y := by
    simp only [extra,hx,hy,Bool.false_eq_true,ite_false,ite_true]
    omega
  exact ⟨hl.le,fun hh => (hl.ne hh).elim⟩

theorem extra_side (hq : 0 < q) : OnSide false (64*q-1) (extra (q := q)) := by
  intro x
  change extra x + extra (mirror x) < 64*q-1
  have hx := index_le x
  have hy := index_le (mirror x)
  rcases branch_pair x with ⟨hs,hw,ht⟩ | ⟨hs,hw⟩
  · have h₁ : index x = 0 := by simp [index,stage,hw]
    have h₂ : index (mirror x) = 0 := by simp [index,stage,ht]
    cases h₃ : side x <;> cases h₄ : side (mirror x) <;>
      simp [extra,h₃,h₄,h₁,h₂] at hs ⊢ <;> omega
  have hl : 32*q ≤ index x + index (mirror x) := by
    unfold index stage
    omega
  cases he : side (mirror x) <;> simp [extra,hs,he] <;> omega

theorem extra_prepare (hq : 0 < q) (hk : 32*q = 2^k) :
    profileCost 2 (rankPool (extra (q := q))) ≤ k+2 := by
  have hm : Monotone (extra (q := q)) := fun _ _ h => (extra_order hq h).1
  have hb (x : Input q) : extra x ≤ 64*q-1 := by
    have hh := index_le x
    unfold extra
    split <;> omega
  have hp : 64*q-1 < 2^(k+1) := by rw [pow_succ,← hk]; omega
  exact (orientedCost hm hb (extra_side hq) (rankPool_fits _) hp).trans (by omega)

theorem extra_join (hq : 0 < q) :
    Run (invariantRules (4+128*q) 2) {core q ∪ rankPool extra} {{target q}} 0 := by
  apply hull_run
  apply Set.singleton_subset_iff.mpr
  apply (hull_two ((core_constants q).mono Set.subset_union_left)).mpr
  intro x y h
  have hm : Monotone (extra (q := q)) := fun _ _ h => (extra_order hq h).1
  obtain ⟨hxy,hs,hf⟩ := core_order (h.restrict Set.subset_union_left)
  have he := (rankPool_precedes hm (h.restrict Set.subset_union_right)).2
  exact target_mono hxy hs (((extra_order hq hxy).2 he).2.2 hf)

theorem extra_meet_order (hq : 0 < q) (h : precedes (core q ∩ rankPool extra) x y) :
    x ≤ y ∧ side x = side y ∧ trim (index x) = trim (index y) := by
  let f := fun z : Input q => decide (side x = side z ∧ trim (index x) = trim (index z))
  have hf : f ∈ core q ∩ rankPool extra := by
    constructor
    · intro i
      apply common_mem
      intro r s hrs he
      obtain ⟨hs,_,ht,_⟩ := (schedule i hrs).2.2.2 he
      simp [f,hs,ht]
    intro r s hrs he
    obtain ⟨hs,ht,_⟩ := (extra_order hq hrs).2 (by simpa using he)
    simp [f,hs,ht]
  have ht : inputs (4+128*q) ⊆ core q ∩ rankPool extra :=
    fun _ hg => ⟨core_inputs q hg,partition_inputs _ _ hg⟩
  exact ⟨h.le ht,of_decide_eq_true (h f hf (decide_eq_true ⟨rfl,rfl⟩))⟩

theorem extra_meet (hq : 0 < q) :
    ∃ c ≤ 2, Run (invariantRules (4+128*q) 2) {core q ∩ rankPool extra} {{target q}} c :=
  repair (fun a => ⟨core_constants q a,rankPool_constants _ a⟩) (extra_meet_order hq)
    trim_order (by intro j; unfold repairTrim repairPair; split <;> omega)

theorem extra_finish (hq : 0 < q) (hk : 32*q = 2^k) :
    ∃ c ≤ k+4, Run (invariantRules (4+128*q) 2)
      ({core q}+{∅}) ({{target q}}+{{target q}}) c := by
  have hl := extra_prepare hq hk
  have hr := ((starting_run 2 (rankPool extra)).left {core q}).trans
    (visible_run 2 (exchange_run (core q) (rankPool extra)))
  obtain ⟨c,hc,he⟩ := extra_meet hq
  exact ⟨_,by omega,hr.trans ((extra_join hq).add he)⟩

theorem odd_batch (hm : 0 < m) (hq : m ≤ q) (hk : 32*q = 2^k) :
    invariantCost 2 {target q} (2*m+1)+1 ≤ m*(2*(1+k)+1)+(k+4) := by
  have hp := hm.trans_le hq
  obtain ⟨U,s,c,hw,hs,hc,hr⟩ := gather_aux (pair (by omega : 32*q-1 < 2^k))
    (recover hp) (m-1) (by omega)
  rw [Nat.sub_add_cancel hm] at hs hc hr
  obtain ⟨e,he,hf⟩ := extra_finish hp hk
  have hsub : U ⊇ core q := fun f h => hw f (fun i _ => h i)
  have ht := ((visible_run 2 (discard_run hsub)).right {∅}).trans hf
  have hu : invariantCost 2 {target q} (2*m+1) ≤ c + (0+e) := by
    apply cost_le
    rw [succ_nsmul,succ_nsmul,show (2*m) • ({{target q}} : Multiset (Pool (4+128*q))) =
      s • {{target q}} + {{target q}} by rw [← hs,succ_nsmul],add_assoc]
    have h₁ := hr.right {∅}
    rw [add_assoc] at h₁
    exact h₁.trans (ht.left _)
  omega

end QGCT.Gap.Slices.ManyCopies
