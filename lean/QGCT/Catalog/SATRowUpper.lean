module

public import QGCT.Catalog.SATInspect

/-!
# An exact upper test for every admissible error quota

The comparator inspects just enough of the second address to leave
t arbitrary data bits. Exactly 2^t row words then remain possible,
one of them the required rejected diagonal.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open _root_.Turing Finset

variable {k h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {R : Finset (Name d)}

namespace Rows

open Paired

variable {u t : ℕ} {i j : Name d}

theorem cells_injective : Function.Injective cells := by
  intro a
  induction a with
  | nil =>
    intro b h
    have hu := congrArg List.length h
    simp at hu
    exact hu.symm
  | cons b a ih =>
    intro z h
    cases z with
    | nil =>
      have hu := congrArg List.length h
      simp at hu
    | cons v z =>
      change [true,true,true,true,true,true,true,b] ++ cells a =
        [true,true,true,true,true,true,true,v] ++ cells z at h
      simp at h
      exact congrArg₂ List.cons h.1 (ih h.2)

theorem exact_prefix (j : Name d) (hu : u ≤ d) :
    (cells (digits j) ++ ending false).take (8*u) = cells ((digits j).take u) := by
  have he : cells (digits j) = cells ((digits j).take u) ++ cells ((digits j).drop u) := by
    rw [← cells_append,List.take_append_drop]
  rw [he,List.append_assoc]
  exact List.take_left' (by simp [min_eq_left hu])

theorem selected (i j : Name d) (p t : ℕ) :
    (sample p i i).take (read d p t) = (sample p i j).take (read d p t) ↔
      j ∈ cluster i (d-t) := by
  have hl : read d p t - (cells (digits i) ++ ending true ++ middle p).length = 8*(d-t) := by
    simp [read,distance]
  rw [pieces,pieces,List.take_append (l₂ := cells (digits i) ++ ending false),
    List.take_append (l₂ := cells (digits j) ++ ending false),hl,
    exact_prefix _ (Nat.sub_le _ _),exact_prefix _ (Nat.sub_le _ _)]
  simp [cluster,cells_injective.eq_iff]

theorem read_le (d p t : ℕ) : read d p t ≤ span d p := by
  unfold read distance span
  omega

def inspection (p t : ℕ) (i : Name d) :=
  Inspect.outside ((sample p i i).take (read d p t))

theorem handled (p : ℕ) (ht : t ≤ d) (i : Name d) : Handles (inspection p t i) p t i := by
  have hl : ((sample p i i).take (read d p t)).length = read d p t := by
    simp [min_eq_left (read_le d p t)]
  have he : misses (inspection p t i) p i = cluster i (d-t) := by
    ext j
    simp only [misses,mem_filter,mem_univ,true_and,inspection,Inspect.outside,Set.mem_ofPred_eq,
      hl,not_not,ne_eq]
    exact selected i j p t
  exact ⟨fun h => h (by rw [hl]),by rw [he,cluster_card _ (Nat.sub_le _ _),
    Nat.sub_sub_self ht]⟩

theorem rate (p t : ℕ) (i : Name d) :
    Cheap (inspection p t i) (span d p) (Census.upper (read d p t)) := by
  have hl : ((sample p i i).take (read d p t)).length = read d p t := by
    simp [min_eq_left (read_le d p t)]
  have hu := Inspect.cheap _ (hl.le.trans (read_le d p t))
  rw [hl] at hu
  exact hu

def Budget (d p t b : ℕ) :=
  ∀ i : Name d, ∃ L, Cheap L (span d p) b ∧ Handles L p t i

theorem upper (d p t : ℕ) : Budget d p t (Census.upper (read d p t)) := by
  intro i
  by_cases ht : t ≤ d
  · exact ⟨_,rate p t i,handled _ ht _⟩
  have hh := handled p (le_refl d) i
  refine ⟨inspection p t i,rate _ _ _,?_,?_⟩
  · simpa only [inspection,read,Nat.sub_eq_zero_of_le (le_of_not_ge ht),Nat.sub_self]
      using hh.1
  exact (card_le_univ _).trans (by simp [Name,Nat.pow_le_pow_right (by decide : 0 < 2)
    (le_of_not_ge ht)])

def cost (d p t : ℕ) := Nat.find (show ∃ b, Budget d p t b from ⟨_,upper d p t⟩)

theorem cost_le : cost d p t ≤ b ↔ Budget d p t b := by
  refine ⟨fun h i => ?_,fun h => Nat.find_min' _ h⟩
  have hh : Budget d p t (cost d p t) := Nat.find_spec _
  obtain ⟨L,hL,hp⟩ := hh i
  exact ⟨L,hL.mono h,hp⟩

theorem sandwich (hs : Census.bits u+h+t < d) (hh : fee d p 0 u ≤ 8*(h*(h-1))) :
    read d p t*(u+1) ≤ cost d p t ∧ cost d p t ≤ Census.upper (read d p t) := by
  obtain ⟨i,hi⟩ := simultaneous hs hh
  obtain ⟨L,hc,hL⟩ := cost_le.mp (le_refl (cost d p t)) i
  exact ⟨(hi _ le_rfl L hL).trans (price_le.mpr hc),cost_le.mpr (upper d p t)⟩

end Rows

end QGCT.Catalog.Split
