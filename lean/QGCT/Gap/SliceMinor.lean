module

public import QGCT.Gap.SliceBound
public import QGCT.Gap.Clauses

/-!
# A common template for all slices

Suppose every slice is obtained from a fixed Boolean function by
renaming or identifying inputs. A price invariant under equality of
slice pools sees at most the ordinary cost of the common function,
independently of the number of different input maps.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {ι : Type*} {m n r s b δ : ℕ} {p : Pool m → ℕ} {φ : ι → BitString n → BitString m}
  {S : Pool m}

def interpreted (S : Pool m) (a : BitString m → BitString r) (U : Pool r) :=
  S ∪ (fun f => f ∘ a) '' U

theorem GateBudget.program (hp : GateBudget p b)
    (a : BitString m → BitString r) (ha : ∀ j, (fun x => a x j) ∈ S)
    {s : ℕ} (c : Program signature r s) :
    p (interpreted S a (available interpretation c)) ≤ p S + s*b := by
  induction c with
  | empty =>
    rw [zero_mul,add_zero]
    apply hp.mono
    apply Set.union_subset Set.Subset.rfl
    rintro _ ⟨_,⟨w,rfl⟩,rfl⟩
    cases w with
    | input j => exact ha j
    | gate j => exact Fin.elim0 j
  | @gate s c line ih =>
    let U := interpreted S a (available interpretation c)
    let v := fun i => c.wireFunction interpretation (line.wires i) ∘ a
    have hv (i) : v i ∈ U := Or.inr ⟨_,⟨line.wires i,rfl⟩,rfl⟩
    rw [Nat.succ_mul,← add_assoc]
    refine le_trans (hp.mono ?_) ((hp.step U line.op v hv).trans (Nat.add_le_add_right ih _))
    apply Set.union_subset (Set.subset_union_left.trans (Set.subset_insert _ _))
    rintro _ ⟨_,⟨w,rfl⟩,rfl⟩
    cases w with
    | input j => exact Set.mem_insert_of_mem _ (Or.inl (ha j))
    | gate i =>
      induction i using Fin.lastCases with
      | last =>
        apply Set.mem_insert_iff.mpr
        left
        rw [Program.wireFunction_gate,Program.gateFunction_gate_last]
        rfl
      | cast j =>
        apply Set.mem_insert_of_mem
        exact Or.inr ⟨_,⟨.gate j,rfl⟩,by rw [Program.wireFunction_gate,Program.wireFunction_gate,
          Program.gateFunction_gate_castSucc]⟩

theorem GateBudget.substitution (hp : GateBudget p b)
    (a : BitString m → BitString r) (ha : ∀ j, (fun x => a x j) ∈ S) (g : BooleanFunction r) :
    p {g ∘ a} ≤ p S + complexity interpretation (single g)*b := by
  obtain ⟨c,hc,he⟩ := exists_computes_size_eq_complexity (I := interpretation) (f := single g)
  rw [← he]
  refine (hp.mono (Set.singleton_subset_iff.mpr ?_)).trans (hp.program a ha c.program)
  exact Or.inr ⟨g,⟨c.outputs 0,funext fun x => congrFun (hc x) 0⟩,rfl⟩

def Minor (g : BooleanFunction r) (v : BooleanFunction n) : Prop :=
  ∃ σ : Fin r → Fin n, v = fun x => g (x ∘ σ)

theorem LocalBound.minor (h : LocalBound φ p δ) (hp : GateBudget p b)
    (hi : Independent φ) (f : BooleanFunction m) (g : BooleanFunction r)
    (hf : ∀ i, Minor g (f ∘ φ i)) :
    p {f} ≤ complexity interpretation (single g)*b + (r+1)*δ := by
  choose σ hσ using hf
  choose x hx hx' using fun j => hi.seen_coord (fun i => σ i j)
  let a := fun (s : BitString m) (j : Fin r) => x j s
  let T := inputs m ∪ Set.range x
  have ht : p T ≤ r*δ := by simpa only [hp.free,zero_add] using h.add x hx
  have hu := hp.substitution a (S := T) (fun j => Or.inr ⟨j,rfl⟩) g
  have hs : Seen φ {g ∘ a} f := by
    intro i
    refine ⟨_,rfl,?_⟩
    rw [hσ i]
    funext y
    have he : a (φ i y) = y ∘ σ i := funext fun j => congrFun (hx' j i) y
    exact congrArg g he
  have hm := (hp.mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))).trans (h _ _ hs)
  rw [Nat.succ_mul]
  omega

theorem Invariant.minor (h : Invariant φ p) (hp : GateBudget p b)
    (hi : Independent φ) (f : BooleanFunction m) (g : BooleanFunction r)
    (hf : ∀ i, Minor g (f ∘ φ i)) :
    p {f} ≤ complexity interpretation (single g)*b := by
  simpa using h.local_zero.minor hp hi f g hf

def orThree : BooleanFunction 3 := fun x => x 0 || (x 1 || x 2)

theorem orThree_cost : complexity interpretation (single orThree) ≤ 2 := by
  have hp (i : Fin 3) : Synthesis interpretation (inputs 3) {fun x => x i} 0 :=
    Synthesis.of_mem ⟨i,rfl⟩
  exact ((hp 0).or ((hp 1).or (hp 2))).complexity_le

theorem target_minor (T : Cover.Triple n) : Minor orThree (Cover.target T) := by
  obtain ⟨i,j,k,_,_,_,he⟩ := card_eq_three.mp T.property
  refine ⟨![i,j,k],?_⟩
  funext x
  apply Bool.eq_iff_iff.mpr
  simp [orThree,Cover.target,Cover.clause,he]

theorem Invariant.triples (h : Invariant φ p) (hp : GateBudget p b)
    (hi : Independent φ) (f : BooleanFunction m)
    (hf : ∀ i, ∃ T : Cover.Triple n, f ∘ φ i = Cover.target T) : p {f} ≤ 2*b := by
  apply (h.minor hp hi f orThree ?_).trans (Nat.mul_le_mul_right _ orThree_cost)
  intro i
  obtain ⟨T,he⟩ := hf i
  rw [he]
  exact target_minor T

end QGCT.Gap.Slices
