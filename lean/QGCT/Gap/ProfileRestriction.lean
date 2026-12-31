module

public import QGCT.Gap.SelfDualRank

/-!
# Substitution for exact profile complexity

A simultaneous change of input variables costs at most the profile
complexity of the new input wires. This applies to arbitrary maps of
Boolean cubes and every tuple depth.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m d s : ℕ} {S T : Pool n} {f : BooleanFunction n}

theorem Trace.inputs_subset (h : Trace d S s) : inputs n ⊆ S := by
  induction h with
  | start => exact Set.Subset.rfl
  | gate _ _ _ _ ih => exact ih.trans (Set.subset_insert _ _)

theorem profileCost_subset (h : S ⊆ hull d T) : profileCost d S ≤ profileCost d T :=
  (profileCost_mono d h).trans ((profileCost_invariant n d).hull_eq _).le

theorem profileCost_inputs (d : ℕ) (S : Pool n) :
    profileCost d (inputs n ∪ S) = profileCost d S := by
  obtain ⟨U,hu,he⟩ := profileCost_spec d S
  exact le_antisymm (profileCost_le hu (Set.union_subset
    (hu.inputs_subset.trans (hull_extensive _ _)) he)) (profileCost_mono d Set.subset_union_right)

theorem profileCost_gate (S : Pool n) (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n)
    (hv : ∀ i, v i ∈ hull d S) :
    profileCost d (insert (applyGate o v) S) ≤ profileCost d S+1 := by
  have ht := (profilePrice n d).step (hull d S) o v hv
  change profileCost d _ ≤ profileCost d (hull d S)+1 at ht
  rw [(profileCost_invariant _ _).hull_eq] at ht
  exact (profileCost_mono d (Set.insert_subset_insert (hull_extensive _ _))).trans ht

def substitute (x : BitString m → BitString n) (S : Pool n) : Pool m :=
  (fun f => f ∘ x) '' S

theorem substitute_hull (x : BitString m → BitString n) (h : f ∈ hull d S) :
    f ∘ x ∈ hull d (substitute x S) := by
  intro z
  obtain ⟨g,hg,he⟩ := mem_hull.mp h (x ∘ z)
  exact ⟨_,⟨g,hg,rfl⟩,he⟩

theorem Trace.substitute_cost (h : Trace d S s) (x : BitString m → BitString n) :
    profileCost d (substitute x S) ≤ profileCost d (substitute x (inputs n))+s := by
  induction h with
  | start => exact le_rfl
  | @gate U j _ o v hv ih =>
    have he : substitute x (insert (applyGate o v) U) =
        insert (applyGate o (fun i => v i ∘ x)) (substitute x U) := Set.image_insert_eq
    rw [he,Nat.add_succ]
    exact (profileCost_gate _ _ _ (fun i => substitute_hull x (hv i))).trans
      (Nat.succ_le_succ ih)

theorem profile_substitution (d : ℕ) (S : Pool n) (x : BitString m → BitString n) :
    profileCost d (substitute x S) ≤ profileCost d (substitute x (inputs n))+profileCost d S := by
  obtain ⟨U,hu,hs⟩ := profileCost_spec d S
  refine (profileCost_subset ?_).trans (hu.substitute_cost x)
  rintro _ ⟨f,hf,rfl⟩
  exact substitute_hull x (hs hf)

def withBit (a : Bool) (x : BitString n) : BitString (n+1) := Fin.cons a x

theorem fix_cost (d : ℕ) (a : Bool) (S : Pool (n+1)) :
    profileCost d (substitute (withBit a) S) ≤ 1+profileCost d S := by
  refine (profile_substitution d S (withBit a)).trans (Nat.add_le_add_right ?_ _)
  have hh : substitute (withBit a) (inputs (n+1)) ⊆ insert (fun _ => a) (inputs n) := by
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    induction i using Fin.cases with
    | zero => exact Set.mem_insert _ _
    | succ j => exact Set.mem_insert_of_mem _ ⟨j,funext fun x => by simp [withBit]⟩
  exact (profileCost_mono d hh).trans (((profilePrice n d).step _ (.const a)
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)).trans (by rw [(profilePrice n d).free]))

end QGCT.Gap.Slices
