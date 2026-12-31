module

public import QGCT.Gap.ZoneTransfer

/-!
# A local certificate with singly exponentially many rational entries

Only a table on D and at most three times its squared cardinality
in inequalities are used. The family D is existential and no bound
on bit complexity of the rational entries is imposed here.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Zone

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {D : Set (Pool n)} {p q : Pool n → ℚ} {r a : ℚ}

def unary (D : Set (Pool n)) (c : ℕ) :=
  univ.image fun z : D × D => (⟨{z.1.val},{z.2.val},c⟩ : Move (Pool n))

def binary (D : Set (Pool n)) :=
  univ.image fun z : D × D => exchange z.1.val z.2.val

theorem unary_card (D : Set (Pool n)) (c : ℕ) : (unary D c).card ≤ Nat.card D ^ 2 := by
  apply card_image_le.trans
  rw [card_univ,Fintype.card_prod,Nat.card_eq_fintype_card,pow_two]

theorem binary_card (D : Set (Pool n)) : (binary D).card ≤ Nat.card D ^ 2 := by
  apply card_image_le.trans
  rw [card_univ,Fintype.card_prod,Nat.card_eq_fintype_card,pow_two]

theorem moves_subset (D : Set (Pool n)) : moves D ⊆ unary D 0 ∪ unary D 1 ∪ binary D := by
  intro m hm
  obtain ⟨hr,ht,hg⟩ := mem_moves.mp hm
  rcases (mem_rules _).mp hr with rfl|⟨S,T,_,rfl⟩|⟨S,T,rfl⟩|⟨S,o,v,_,rfl⟩
  · exact mem_union_left _ (mem_union_left _ (mem_image.mpr
      ⟨(⟨_,kept_one.mp ht⟩,⟨_,kept_one.mp hg⟩),mem_univ _,rfl⟩))
  · exact mem_union_left _ (mem_union_left _ (mem_image.mpr
      ⟨(⟨_,kept_one.mp ht⟩,⟨_,kept_one.mp hg⟩),mem_univ _,rfl⟩))
  · obtain ⟨hs,ht⟩ := kept_add.mp ht
    exact mem_union_right _ (mem_image.mpr
      ⟨(⟨_,kept_one.mp hs⟩,⟨_,kept_one.mp ht⟩),mem_univ _,rfl⟩)
  exact mem_union_left _ (mem_union_right _ (mem_image.mpr
    ⟨(⟨_,kept_one.mp ht⟩,⟨_,kept_one.mp hg⟩),mem_univ _,rfl⟩))

theorem moves_card (D : Set (Pool n)) : (moves D).card ≤ 3 * Nat.card D ^ 2 := by
  refine (card_le_card (moves_subset D)).trans ((card_union_le _ _).trans ?_)
  have hu := (card_union_le _ _).trans (Nat.add_le_add (unary_card D 0) (unary_card D 1))
  have hb := binary_card D
  omega

def read (w : D → ℚ) (S : Pool n) := if h : S ∈ D then w ⟨S,h⟩ else 0

theorem read_entry (w : D → ℚ) (hs : S ∈ D) : read w S = w ⟨S,hs⟩ :=
  dite_eq_left hs

def table (D : Set (Pool n)) (p : Pool n → ℚ) := fun S : D => p S.val

theorem agrees (hs : S ∈ D) (p : Pool n → ℚ) : read (table D p) S = p S := by
  rw [read_entry _ hs]
  rfl

theorem agrees_many {A : Multiset (Pool n)} (hs : Kept D A) (p : Pool n → ℚ) :
    load (read (table D p)) A = load p A := by
  unfold load
  rw [Multiset.map_congr rfl (fun _ he => agrees (hs _ he) p)]

theorem feasible_table (hp : Feasible (moves D) p) : Feasible (moves D) (read (table D p)) := by
  intro m hm
  obtain ⟨_,ht,hg⟩ := mem_moves.mp hm
  rw [agrees_many ht,agrees_many hg]
  exact hp m hm

def Test (D : Set (Pool n)) (b : ℕ) (T : Pool n) :=
  T ∉ D ∨ ∃ w : D → ℚ, Feasible (moves D) (read w) ∧ (b:ℝ) ≤ ratio (read w) T

theorem Down.complete (h : Down D) (hl : (b:ℝ) ≤ maximumPrice T) : Test D b T := by
  by_cases ht : T ∈ D
  · obtain ⟨p,hp,he⟩ := local_complete D T
    refine .inr ⟨table D p,feasible_table hp,?_⟩
    rw [ratio,agrees ht,agrees h.empty]
    exact hl.trans_eq he.symm
  exact .inl ht

theorem Region.sound (h : Region D (threshold b b) q) (ht : Test D b T) :
    b ≤ poolCost T := by
  rcases ht with he|⟨w,hw,hv⟩
  · by_contra! hh
    have hl := (maximum_le_cost T).trans (Nat.cast_le.mpr hh.le)
    apply he
    apply h.target (show (0:ℚ) ≤ b by positivity)
    simpa only [Rat.cast_natCast,Nat.cast_succ] using margin b hl
  exact h.transfer hw le_rfl le_rfl hv

theorem finite_test (n b : ℕ) : ∃ D : Set (Pool n),
    Nat.card D ≤ 2^stateBits n b b ∧ (moves D).card ≤ 3 * (2^stateBits n b b)^2 ∧
    (∀ S ∈ D, (Balance.paid S).card < 2*(threshold b b+1)) ∧
    ∀ T : Pool n, ((b:ℝ) ≤ maximumPrice T → Test D b T) ∧ (Test D b T → b ≤ poolCost T) := by
  obtain ⟨D,q,h⟩ := region n (show 0 < threshold b b by unfold threshold; positivity)
  exact ⟨D,h.card,(moves_card D).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.card _)),
    h.small,fun _ => ⟨h.toDown.complete,h.sound⟩⟩

end QGCT.Gap.Library.Zone
