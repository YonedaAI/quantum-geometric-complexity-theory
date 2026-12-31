module

public import QGCT.Catalog.SATFrontier
public import QGCT.Catalog.SATRobust

/-!
# An error allowance on the positive companions of one negative word

The row of address i consists of one negative (i,i) and 2^d−1
positive words (i,j). A candidate must reject the negative but can
also reject up to 2^t−1 of these positives. There are no constraints
on any other row.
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

variable {u t : ℕ} {i j : Name d} {L : Set (List Bool)}

def cluster (i : Name d) (u : ℕ) :=
  univ.filter (fun j : Name d => (digits i).take u = (digits j).take u)

theorem cluster_card (i : Name d) (hu : u ≤ d) :
    (cluster i u).card = 2^(d-u) := by
  choose f hf using fun j : ↥(cluster i u) =>
    words (show ((digits j.val).drop u).length = d-u by simp)
  have hi : Function.Injective f := by
    intro j k he
    apply Subtype.ext
    apply digits_inj
    have hx := (hf j).symm.trans ((congrArg List.ofFn he).trans (hf k))
    have hy := (mem_filter.mp j.property).2.symm.trans (mem_filter.mp k.property).2
    rw [← List.take_append_drop u (digits j.val),← List.take_append_drop u (digits k.val),hy,hx]
  have hs : Function.Surjective f := by
    intro z
    have hl : ((digits i).take u).length = u := by simp [min_eq_left hu]
    obtain ⟨j,hj⟩ := realizes ((digits i).take u ++ List.ofFn z)
      (show _ = d by rw [List.length_append,hl,List.length_ofFn]; omega)
    have ha : j ∈ cluster i u := mem_filter.mpr ⟨mem_univ _,by
      rw [hj,List.take_left' hl]⟩
    refine ⟨⟨j,ha⟩,List.ofFn_inj.mp ?_⟩
    rw [hf]
    exact (congrArg (List.drop u) hj).trans (List.drop_left' hl)
  have hh := Fintype.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)
  simpa [BitString] using hh

def read (d p t : ℕ) := distance d p + 8*(d-t)

theorem read_eq (ht : t ≤ d) : read d p t = span d p - 19 - 8*t := by
  unfold read distance span
  omega

theorem same_before (ht : t < d) (hj : j ∈ cluster i (d-t-1)) (p : ℕ) :
    (sample p i i).take (read d p t-1) = (sample p i j).take (read d p t-1) := by
  rw [pieces,pieces,List.take_append (l₂ := cells (digits i) ++ ending false),
    List.take_append (l₂ := cells (digits j) ++ ending false)]
  apply congrArg
  exact take_cells (by omega : d-t-1 ≤ d) (by simp [read,distance]; omega)
    (mem_filter.mp hj).2 _

def misses (L : Set (List Bool)) (p : ℕ) (i : Name d) :=
  univ.filter (fun j => sample p i j ∉ L)

def Handles (L : Set (List Bool)) (p t : ℕ) (i : Name d) :=
  sample p i i ∉ L ∧ (misses L p i).card ≤ 2^t

theorem witness (H : Handles L p t i) (ht : t < d) :
    ∃ j : Name d, sample p i j ∈ L ∧
      (sample p i i).take (read d p t-1) = (sample p i j).take (read d p t-1) := by
  have hu : ¬ cluster i (d-t-1) ⊆ misses L p i := by
    intro hh
    have hc := (card_le_card hh).trans H.2
    rw [cluster_card _ (by omega),show d-(d-t-1) = t+1 by omega] at hc
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _)).not_ge hc
  obtain ⟨j,hj,he⟩ := not_subset.mp hu
  exact ⟨j,by simpa [misses] using he,same_before ht hj _⟩

theorem time (H : Slice M L (span d p) T S) (hi : Handles L p t i) (ht : t < d) :
    read d p t ≤ T := by
  by_contra! hn
  obtain ⟨j,hj,hx⟩ := witness hi ht
  have hw := sample_length p i i
  have hz := sample_length p i j
  have hm := (Census.locality M (hw.trans hz.symm) hx (T := T) (by omega)).1
  have ho := congrArg WorkOutputSnap.output hm
  change (M.runFrom (M.initCfg _) T).output = (M.runFrom (M.initCfg _) T).output at ho
  rw [((H _ hw).runFrom_of_le le_rfl).2,((H _ hz).runFrom_of_le le_rfl).2] at ho
  simp [MultiTapeTM.indicator,hi.1,hj] at ho

end Rows

end QGCT.Catalog.Split
