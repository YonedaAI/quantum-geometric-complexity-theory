module

public import QGCT.Gap.SupportPools

/-!
# All single omissions in one linear-size Boolean circuit

Thread a common conjunction into the smaller problem, retaining
the full product as an additional output. Removing one index from
the problem then costs just three gates.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Fast

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {ι : Type} {n c : ℕ} {S : Pool n} {a : BooleanFunction n}

def all (v : ι → BooleanFunction n) (s : Finset ι) : BooleanFunction n :=
  fun x => decide (∀ i ∈ s, v i x = true)

def without (v : ι → BooleanFunction n) (s : Finset ι) (a : BooleanFunction n)
    (i : ι) : BooleanFunction n :=
  fun x => a x && all v (s.erase i) x

def pieces (v : ι → BooleanFunction n) (s : Finset ι) (a : BooleanFunction n) : Pool n :=
  insert (all v s) (without v s a '' (s : Set ι))

theorem all_insert (v : ι → BooleanFunction n) (s : Finset ι) (i : ι) :
    all v (insert i s) = (fun x => v i x && all v s x) := by
  exact funext fun x => Bool.eq_iff_iff.mpr (by simp [all])

theorem without_head (v : ι → BooleanFunction n) {s : Finset ι} {i : ι} (hi : i ∉ s)
    (a : BooleanFunction n) :
    without v (insert i s) a i = (fun x => a x && all v s x) := by
  funext x
  simp [without,hi]

theorem without_tail (v : ι → BooleanFunction n) (s : Finset ι) {i j : ι} (he : j ≠ i)
    (a : BooleanFunction n) :
    without v (insert i s) a j = without v s (fun x => a x && v i x) j := by
  funext x
  rw [without,erase_insert_of_ne he.symm,all_insert,without,Bool.and_assoc]

theorem pieces_gates (v : ι → BooleanFunction n) (hv : ∀ i, v i ∈ S)
    (s : Finset ι) (ha : a ∈ S) :
    Synthesis interpretation S (pieces v s a) (3*s.card+1) := by
  induction s using Finset.induction_on generalizing S a with
  | empty =>
    have he : all v ∅ = fun _ => true := funext fun _ => by simp [all]
    simpa [pieces,he] using (Synthesis.const (s := S) true)
  | @insert i s hi ih =>
    let w := fun x => a x && v i x
    have hw : Synthesis interpretation S {w} 1 :=
      (Synthesis.of_mem ha).and (Synthesis.of_mem (hv i))
    have ht := ih (S := S ∪ {w}) (a := w) (fun j => Or.inl (hv j)) (Or.inr rfl)
    let U : Pool n := S ∪ ({w} ∪ pieces v s w)
    have hp : all v s ∈ U := Or.inr (Or.inr (Set.mem_insert _ _))
    have hq : a ∈ U := Or.inl ha
    have hr : v i ∈ U := Or.inl (hv i)
    have hu : Synthesis interpretation U {all v (insert i s)} 1 := by
      rw [all_insert]
      exact (Synthesis.of_mem hr).and (Synthesis.of_mem hp)
    have hx : Synthesis interpretation U {without v (insert i s) a i} 1 := by
      rw [without_head _ hi]
      exact (Synthesis.of_mem hq).and (Synthesis.of_mem hp)
    refine ((hw.comp ht).comp (hu.union hx)).mono Set.Subset.rfl ?_
      (by rw [card_insert_of_notMem hi]; omega)
    rintro _ (rfl | ⟨j,hj,rfl⟩)
    · exact Or.inr (Or.inl rfl)
    by_cases he : j = i
    · subst j; exact Or.inr (Or.inr rfl)
    exact Or.inl (Or.inr (Set.mem_insert_of_mem _
      ⟨j,(mem_insert.mp hj).resolve_left he,(without_tail _ _ he _).symm⟩))

variable [Fintype ι]

def whole (v : ι → BooleanFunction n) := all v univ
def except (v : ι → BooleanFunction n) (i : ι) := all v (univ.erase i)
def parts (v : ι → BooleanFunction n) : Pool n := insert (whole v) (Set.range (except v))

theorem parts_gates (v : ι → BooleanFunction n) (hv : ∀ i, v i ∈ S) :
    Synthesis interpretation S (parts v) (3*Fintype.card ι+2) := by
  let a : BooleanFunction n := fun _ => true
  have ht := pieces_gates (S := S ∪ {a}) (a := a) v (fun i => Or.inl (hv i)) univ (Or.inr rfl)
  have he : pieces v univ a = parts v := by
    have hh : without v univ a = except v :=
      funext fun _ => funext fun _ => by simp [without,a,except]
    simp only [parts,pieces,hh,whole,coe_univ,Set.image_univ]
  rw [he,card_univ] at ht
  exact ((Synthesis.const true).trans ht).mono Set.Subset.rfl Set.Subset.rfl (by omega)

theorem family (v : ι → BooleanFunction n)
    (h : ∀ i, Synthesis interpretation S {v i} c) :
    Synthesis interpretation S (Set.range v) (c*Fintype.card ι) := by
  simpa [Set.iUnion_singleton_eq_range,Nat.mul_comm] using
    Synthesis.iUnion (fun i => {v i}) (fun _ => c) h

end QGCT.Gap.Slices.Fast
