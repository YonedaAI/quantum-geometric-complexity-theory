module

public import QGCT.Gap.GatherBranches

/-!
# Packing each pair with complementary rank constraints

The union determines the target for free. The intersection keeps
the side bit and every block except the one indexed by the pair.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.ManyCopies

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {q k : ℕ} {x y : Input q}

def u (i : Fin q) (x : Input q) :=
  if side x then 32*q-1-late (index x) else early i (index x)

def v (i : Fin q) (x : Input q) :=
  if side x then 32*q-1-early i (index x) else late (index x)

theorem schedule (i : Fin q) (h : x ≤ y) :
    u i x ≤ u i y ∧ v i x ≤ v i y ∧
    (u i x = u i y → v i x = v i y → side x = side y ∧ index x = index y) ∧
    ((u i x = u i y ∨ v i x = v i y) →
      side x = side y ∧ fixed (index x) = fixed (index y) ∧
      trim (index x) = trim (index y) ∧
      ∀ a, a ≠ i → block a (index x) = block a (index y)) := by
  have hq : 0 < q := Nat.zero_lt_of_lt i.isLt
  have ex := early_bound i (index_le x)
  have ey := early_bound i (index_le y)
  have lx := late_bound hq (index_le x)
  have ly := late_bound hq (index_le y)
  rcases index_order h with ⟨hx,hy,he⟩ | ⟨hx,hy,he⟩ | ⟨hx,hy,he⟩
  · simp only [u,v,hx,hy,Bool.false_eq_true,ite_false,true_and]
    exact ⟨early_mono i he,late_mono he,same_stage i he,fun hh =>
      ⟨fixed_equal i he hh,trim_equal i he hh,fun _ hi => block_equal hi he hh⟩⟩
  · simp only [u,v,hx,hy,ite_true,true_and]
    have hl := late_mono he
    have hu := early_mono i he
    refine ⟨Nat.sub_le_sub_left hl _,Nat.sub_le_sub_left hu _,?_,?_⟩
    · intro h₁ h₂
      exact (same_stage i he (by omega) (by omega)).symm
    intro hh
    have heq : early i (index y) = early i (index x) ∨ late (index y) = late (index x) := by omega
    exact ⟨(fixed_equal i he heq).symm,(trim_equal i he heq).symm,
      fun _ ha => (block_equal ha he heq).symm⟩
  have hc : u i x < u i y ∧ v i x < v i y := by
    have he₀ := early_start i
    have hl₀ : late 0 = 2 := by decide
    simp only [u,v,hx,hy,Bool.false_eq_true,ite_false,ite_true]
    rcases he with he | he <;> rw [he] <;> omega
  exact ⟨hc.1.le,hc.2.le,fun hu => (hc.1.ne hu).elim,
    fun h => (h.elim hc.1.ne hc.2.ne).elim⟩

theorem onSides (i : Fin q) : OnSide false (32*q-1) (u i) ∧ OnSide true (32*q-1) (v i) := by
  have hq : 0 < q := Nat.zero_lt_of_lt i.isLt
  suffices h : ∀ x, u i x+u i (mirror x) < 32*q-1 ∧
      32*q-1 < v i x+v i (mirror x) from ⟨fun x => (h x).1,fun x => (h x).2⟩
  intro x
  rcases branch_pair x with ⟨hs,hx,hy⟩ | ⟨hs,hw⟩
  · have hl₀ : late 0 = 2 := by decide
    have h₁ : index x = 0 := by simp [index,stage,hx]
    have h₂ : index (mirror x) = 0 := by simp [index,stage,hy]
    cases h₃ : side x <;> cases h₄ : side (mirror x) <;>
      simp [u,v,h₃,h₄,h₁,h₂,early_start,hl₀] at hs ⊢ <;> omega
  have he : early i (index x)+early i (index (mirror x)) < 32*q-1 :=
    early_pair i _ _
  have hl : 32*q-1 < late (index x)+late (index (mirror x)) := late_pair hq hw
  have lx := late_bound hq (index_le x)
  have ly := late_bound hq (index_le (mirror x))
  cases h₁ : side (mirror x) <;> simp [u,v,hs,h₁] <;> omega

def auxiliary (i : Fin q) : Pool (4+128*q) := rankPool (u i) ∩ rankPool (v i)

theorem pair (hk : 32*q-1 < 2^k) (i : Fin q) :
    ∃ c ≤ 2*(1+k), Run (invariantRules (4+128*q) 2)
      ({∅}+{∅}) ({{target q}} + {auxiliary i}) c := by
  have hq : 0 < q := Nat.zero_lt_of_lt i.isLt
  have hm : Monotone (u i) := fun _ _ h => (schedule i h).1
  have hn : Monotone (v i) := fun _ _ h => (schedule i h).2.1
  obtain ⟨hu,hv⟩ := onSides i
  have h₁ := orientedCost hm (fun x => by
    have hx : u i x + u i (mirror x) < 32*q-1 := hu x
    exact le_trans (Nat.le_add_right _ _) hx.le) hu (rankPool_fits (u i)) hk
  have h₂ := orientedCost hn (fun x => by
    have hx := late_bound hq (index_le x)
    unfold v
    split <;> omega) hv (rankPool_fits (v i)) hk
  have join : Run (invariantRules (4+128*q) 2)
      {rankPool (u i) ∪ rankPool (v i)} {{target q}} 0 := by
    apply hull_run
    apply Set.singleton_subset_iff.mpr
    apply (hull_two ((rankPool_constants _).mono Set.subset_union_left)).mpr
    intro x y h
    obtain ⟨hxy,hl⟩ := rankPool_precedes hm (h.restrict Set.subset_union_left)
    have hr := (rankPool_precedes hn (h.restrict Set.subset_union_right)).2
    obtain ⟨hs,he⟩ := (schedule i hxy).2.2.1 hl hr
    exact target_mono hxy hs he
  have hh := ((starting_run 2 (rankPool (u i))).add (starting_run 2 (rankPool (v i)))).trans
    (visible_run 2 (exchange_run _ _))
  exact ⟨_,by omega,hh.trans (join.right _)⟩

end QGCT.Gap.Slices.ManyCopies
