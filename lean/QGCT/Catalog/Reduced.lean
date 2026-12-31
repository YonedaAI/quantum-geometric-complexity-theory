module

public import QGCT.Catalog.Minimum

/-!
# A shorter executable syntax catalog

The address is an index into successive blocks of retained programs.
The filter and unranking depend only on finite program syntax. The
semantic completeness theorem uses a least optimal program as a witness.
-/

@[expose] public section

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Reduced

def capacity (m : ℕ) : ℕ → ℕ
  | 0 => (selected m 0).card
  | r + 1 => capacity m r + (selected m (r+1)).card

def bits (m r : ℕ) := Nat.clog 2 (capacity m r)

theorem bits_mono (m : ℕ) : Monotone (bits m) :=
  monotone_nat_of_le_succ fun _ => Nat.clog_mono_right _ (Nat.le_add_right _ _)

theorem capacity_le (m r : ℕ) : capacity m r ≤ 2 ^ bits m r :=
  Nat.le_pow_clog (by decide) _

theorem capacity_reduced (m r : ℕ) : capacity m r ≤ Catalog.capacity m r := by
  have hc (k) : (selected m k).card ≤ count m k :=
    (Finset.card_le_univ _).trans (Fintype.card_fin _).le
  induction r with
  | zero => exact hc 0
  | succ r ih => exact Nat.add_le_add ih (hc _)

theorem bits_reduced (m r : ℕ) : bits m r ≤ Catalog.bits m r :=
  Nat.clog_mono_right _ (capacity_reduced m r)

def unrank (m : ℕ) : (r : ℕ) → Fin (capacity m r) → Entry m r
  | 0 => fun i => ⟨0,le_rfl,representative m 0 i⟩
  | r + 1 => fun i =>
    Sum.elim
      (fun j => (unrank m r j).extend (Nat.le_succ _))
      (fun j => ⟨r+1,le_rfl,representative m (r+1) j⟩)
      (finSumFinEquiv.symm i)

theorem unrank_complete (h : k ≤ r) (i : Fin (selected m k).card) :
    ∃ j, unrank m r j = ⟨k,h,representative m k i⟩ := by
  induction r with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero h
    exact ⟨i,rfl⟩
  | succ r ih =>
    rcases h.eq_or_lt with he|hl
    · subst k
      refine ⟨finSumFinEquiv (m := capacity m r) (Sum.inr i),?_⟩
      simp only [unrank, Equiv.symm_apply_apply, Sum.elim_inr]
    obtain ⟨j,hj⟩ := ih (Nat.le_of_lt_succ hl)
    refine ⟨finSumFinEquiv (n := (selected m (r+1)).card) (Sum.inl j),?_⟩
    simp only [unrank, Equiv.symm_apply_apply, Sum.elim_inl]
    rw [hj]
    rfl

def decode (m r : ℕ) (i : Fin (2 ^ bits m r)) : Entry m r :=
  if h : i.val < capacity m r then unrank m r ⟨i.val,h⟩ else ⟨0,Nat.zero_le _,.empty⟩

theorem decode_complete (h : k ≤ r) (i : Fin (selected m k).card) :
    ∃ j, decode m r j = ⟨k,h,representative m k i⟩ := by
  obtain ⟨j,hj⟩ := unrank_complete h i
  refine ⟨j.castLE (capacity_le _ _),?_⟩
  unfold decode
  split
  · exact hj
  rename_i hn
  exact False.elim (hn j.isLt)

def covers (m r : ℕ) (i : Fin (2 ^ bits m r)) : Pool m :=
  available interpretation (decode m r i).program

theorem filtered_iff {R : ℕ} (h : r ≤ R) (S : Pool m) :
    poolCost S ≤ r ↔ ∃ i, (decode m R i).size ≤ r ∧ S ⊆ covers m R i := by
  constructor
  · intro hs
    obtain ⟨i,hi⟩ := representative_exists S
    obtain ⟨j,hj⟩ := decode_complete (hs.trans h) i
    refine ⟨j,?_⟩
    rw [covers,hj]
    exact ⟨hs,hi⟩
  rintro ⟨i,hi,hp⟩
  exact (poolCost_le (decode m R i).program hp).trans hi

theorem cover_iff (m r : ℕ) (S : Pool m) :
    poolCost S ≤ r ↔ ∃ i, S ⊆ covers m r i := by
  rw [filtered_iff (le_refl r) S]
  exact exists_congr fun i => and_iff_right (decode m r i).bound

theorem minimum_width (m r : ℕ) : width m r ≤ bits m r :=
  Exact.width_le (A := covers m r) (r := r) (cover_iff _ _)

/-- One common address space indexed by every budget up to `R`. -/
def uniform (m R r : ℕ) (i : Fin (2 ^ bits m R)) : Pool m :=
  if (decode m R i).size ≤ r then covers m R i else inputs m

theorem uniform_mono {R : ℕ} (i : Fin (2 ^ bits m R)) :
    Monotone (fun r => uniform m R r i) := by
  intro a b h
  dsimp only [uniform]
  by_cases ha : (decode m R i).size ≤ a
  · rw [ite_eq_left ha,ite_eq_left (ha.trans h)]
  rw [ite_eq_right ha]
  split
  · exact inputs_subset_available _
  exact Set.Subset.rfl

theorem uniform_iff {R : ℕ} (h : r ≤ R) (S : Pool m) :
    poolCost S ≤ r ↔ ∃ i, S ⊆ uniform m R r i := by
  constructor
  · intro hs
    obtain ⟨i,hi,hp⟩ := (filtered_iff h S).mp hs
    exact ⟨i,by rw [uniform,ite_eq_left hi]; exact hp⟩
  rintro ⟨i,hi⟩
  unfold uniform at hi
  split at hi
  · rename_i hs
    exact (poolCost_le (decode m R i).program hi).trans hs
  exact ((optimalPrice m).mono hi).trans ((optimalPrice m).free.le.trans (Nat.zero_le _))

theorem threshold_iff {R : ℕ} (a : Fin R) (S : Pool m) :
    (¬ a.val < min (poolCost S) R) ↔ ∃ i, S ⊆ uniform m R a.val i := by
  rw [← uniform_iff a.isLt.le S]
  omega

end Reduced

end QGCT.Catalog
