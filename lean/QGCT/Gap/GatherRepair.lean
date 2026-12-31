module

public import QGCT.Gap.GatherSchedule

/-!
# One negation per recovered pool and two for the last pool

The indicator of a fixed block and side value is present in all
but at most one auxiliary pool. Thus comparable points in the
recovered library have fixed side and fixed odd count. In the
final common pool every fourth boundary still survives.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.ManyCopies

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {q k m : ℕ} {x y : Input q}

def library (q : ℕ) := almostAll (auxiliary (q := q))
def core (q : ℕ) := common (auxiliary (q := q))

theorem core_constants (q : ℕ) : HasConstants (core q) :=
  fun a _ => ⟨rankPool_constants _ a,rankPool_constants _ a⟩

theorem core_inputs (q : ℕ) : inputs (4+128*q) ⊆ core q :=
  fun _ h _ => ⟨partition_inputs _ _ h,partition_inputs _ _ h⟩

theorem core_subset (hq : 0 < q) : core q ⊆ library q :=
  fun _ h => ⟨⟨0,hq⟩,fun i _ => h i⟩

theorem core_order (h : precedes (core q) x y) :
    x ≤ y ∧ side x = side y ∧ fixed (index x) = fixed (index y) := by
  let f := fun z : Input q => decide (side x = side z ∧ fixed (index x) = fixed (index z))
  have hf : f ∈ core q := by
    intro i
    apply common_mem
    intro r s hrs he
    obtain ⟨hs,hb,_⟩ := (schedule i hrs).2.2.2 he
    simp [f,hs,hb]
  exact ⟨h.le (core_inputs q),of_decide_eq_true (h f hf (decide_eq_true ⟨rfl,rfl⟩))⟩

theorem block_order (a : Fin q) (h : precedes (library q) x y) :
    block a (index x) = block a (index y) := by
  let f := fun z : Input q => decide (block a (index x) = block a (index z))
  have hf : f ∈ library q := by
    refine ⟨a,?_⟩
    intro i hi
    apply common_mem
    intro r s hrs he
    have hh := (schedule i hrs).2.2.2 he
    simp [f,hh.2.2.2 a (Ne.symm hi)]
  exact of_decide_eq_true (h f hf (decide_eq_true rfl))

theorem library_order (hq : 0 < q) (h : precedes (library q) x y) :
    x ≤ y ∧ side x = side y ∧ odds (index x) = odds (index y) := by
  obtain ⟨hxy,hs,hf⟩ := core_order (h.restrict (core_subset hq))
  exact ⟨hxy,hs,odds_equal (index_le x) (index_le y) hf fun a => block_order a h⟩

def repairRank (k : ℕ) (b : ℕ → ℕ) (x : Input q) :=
  if side x then 2^k-1-b (index x) else b (index x)

theorem repair {S : Pool (4+128*q)} {p b : ℕ → ℕ} (hc : HasConstants S)
    (hs : ∀ {x y}, precedes S x y → x ≤ y ∧ side x = side y ∧ p (index x) = p (index y))
    (hp : ∀ {j l}, j ≤ l → p j = p l → b j ≤ b l ∧ (b j = b l → j = l))
    (hb : ∀ j, b j < 2^k) :
    ∃ c ≤ k, Run (invariantRules (4+128*q) 2) {S} {{target q}} c := by
  have hr {x y} (h : precedes S x y) :
      repairRank k b x ≤ repairRank k b y ∧
      (repairRank k b x = repairRank k b y → index x = index y) := by
    obtain ⟨hxy,he,ho⟩ := hs h
    rcases index_order hxy with ⟨hx,hy,ht⟩ | ⟨hx,hy,ht⟩ | ⟨hx,hy,_⟩
    · simpa [repairRank,hx,hy] using hp ht ho
    · obtain ⟨h₁,h₂⟩ := hp ht ho.symm
      have hl := hb (index x)
      have hu := hb (index y)
      simp only [repairRank,hx,hy,ite_true]
      exact ⟨Nat.sub_le_sub_left h₁ _,fun hz => (h₂ (by omega)).symm⟩
    simp [hx,hy] at he
  apply relative_two hc (repairRank k b) (fun _ _ h => (hr h).1)
  · rintro x y h he _ hf
    rw [Set.mem_singleton_iff.mp hf]
    obtain ⟨hxy,heq,_⟩ := hs h
    exact target_mono hxy heq ((hr h).2 he)
  intro x
  have hh := hb (index x)
  unfold repairRank
  split <;> omega

theorem recover (hq : 0 < q) :
    ∃ c ≤ 1, Run (invariantRules (4+128*q) 2) {library q} {{target q}} c :=
  repair ((core_constants q).mono (core_subset hq)) (library_order hq) repair_order
    (by intro j; unfold repairBit; omega)

theorem last :
    ∃ c ≤ 2, Run (invariantRules (4+128*q) 2) {core q} {{target q}} c :=
  repair (core_constants q) core_order pair_order (by intro j; unfold repairPair; omega)

theorem batch (hm : 0 < m) (hq : m ≤ q) (hk : 32*q-1 < 2^k) :
    invariantCost 2 {target q} (2*m)+1 ≤ m*(2*(1+k)+1)+2 :=
  gather_bound hm hq (pair hk) (recover (hm.trans_le hq)) last

end QGCT.Gap.Slices.ManyCopies
