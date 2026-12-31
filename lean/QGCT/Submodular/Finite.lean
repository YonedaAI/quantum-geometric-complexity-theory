module

public import QGCT.Submodular.Repair
public import Mathlib.Data.Fintype.Powerset

/-!
# Bounded branching supports high submodular prices

The one-step relation is arbitrary. For example, it may depend on the
entire pool, have unbounded arity, expose free inputs or depend on the
input length. The branching hypothesis is needed only on small pools.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace QGCT.Balance

variable {X : Type*} [DecidableEq X] [Fintype X] (moves : Finset X → Finset X)
variable {M B L : ℕ}

def children (M : ℕ) (s : Finset X) : Finset (Finset X) :=
  univ.filter fun t => t.card ≤ M ∧ ∃ x ∈ t, t.erase x = s

lemma occurs {s : Finset X} {x : X} (h : s.card < M) (hx : x ∉ s) :
    insert x s ∈ children M s := by
  simp only [children, mem_filter, mem_univ, true_and, card_insert_of_notMem hx]
  exact ⟨h, x, mem_insert_self _ _, erase_insert hx⟩

lemma parent_bound (M : ℕ) (t : Finset X) :
    (univ.filter fun s => t ∈ children M s).card ≤ M := by
  by_cases ht : t.card ≤ M
  · refine le_trans (card_le_card ?_) (card_image_le (f := fun x => t.erase x) (s := t) |>.trans ht)
    intro s hs
    obtain ⟨x, hx, h⟩ := (mem_filter.mp (mem_filter.mp hs).2).2.2
    exact mem_image.mpr ⟨x, hx, h⟩
  · simp [children, ht]

def poolSystem (hB : 1 ≤ B) (hM : M ≤ B)
    (br : ∀ s, s.card < M → (moves s).card ≤ B) : System (Finset X) B where
  forward s := if s.card < M then (moves s).image (fun x => insert x s) else ∅
  child := children M
  merge := (· ∪ ·)
  pos := by exact_mod_cast Nat.succ_le_iff.mp hB
  out s := by
    split
    · next h => exact_mod_cast card_image_le.trans (br s h)
    · simp
  back t := by
    have h : (↑(univ.filter fun s => t ∈ children M s).card : ℝ) ≤ B := by
      exact_mod_cast (parent_bound M t).trans hM
    convert h using 1
    congr 2
    ext s
    simp

/-- The bound on the number of cheap states counts *pools*, so it
also holds for any injection into the state space. -/
structure High (M L : ℕ) (v : Finset X → ℕ) : Prop where
  squares : Squares v
  base : v ∅ ≤ 3
  step (s) {x} : x ∈ moves s → v (insert x s) ≤ v s + L*(2*M+1)
  cap (s) : v s ≤ L*M^2
  few (m : ℕ) : m ≤ L*M^2 → (univ.filter fun s => v s < m).card ≤ 2^m

theorem high_of_code (hB : 1 ≤ B) (hM : M ≤ B)
    (br : ∀ s, s.card < M → (moves s).card ≤ B)
    {k : Finset X → ℕ} (hk : (poolSystem moves hB hM br).Code ∅ L k) :
    High moves M L (repair M L k) := by
  let G := poolSystem moves hB hM br
  refine ⟨repair_squares ?_ ?_, ?_, ?_, repair_le, ?_⟩
  · intro s hs x hx
    exact hk.down (occurs hs hx)
  · intro s hs x hx y hy
    have h := hk.square (s := s) (t := insert x s) (u := insert y s)
      (occurs hs hx) (occurs hs hy)
    have hu : G.merge (insert x s) (insert y s) = insert x (insert y s) := by
      change (insert x s) ∪ (insert y s) = _
      ext z
      simp only [mem_union, mem_insert]
      tauto
    rw [hu] at h
    exact h
  · exact (min_le_right _ _).trans (by simpa [raw, area] using hk.base)
  · intro s x hx
    apply repair_step
    intro hs
    apply hk.up
    change insert x s ∈ if s.card < M then (moves s).image (fun x => insert x s) else ∅
    rw [ite_eq_left hs]
    exact mem_image_of_mem _ hx
  · intro m hm
    refine le_trans (card_le_card ?_) (hk.few m)
    intro s hs
    have ht := (mem_filter.mp hs).2
    unfold repair raw at ht
    exact mem_filter.mpr ⟨mem_univ _, by omega⟩

theorem high_exists (hB : 1 ≤ B) (hM : M ≤ B)
    (br : ∀ s, s.card < M → (moves s).card ≤ B)
    (hL : 32*B ≤ 2^L) : ∃ v : Finset X → ℕ, High moves M L v := by
  let G := poolSystem moves hB hM br
  obtain ⟨k, hk⟩ := G.code_exists ∅ (by exact_mod_cast hB)
    (show 32*(B:ℝ) ≤ 2^L from by exact_mod_cast hL)
  exact ⟨_, high_of_code moves hB hM br hk⟩

end QGCT.Balance
