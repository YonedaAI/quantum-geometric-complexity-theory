module

public import QGCT.Gap.LibraryCost

/-!
# The strongest ordinary gate price respecting all d-row profiles

A profile records the set of joint responses of all available wires
on one ordered tuple of d inputs. A wire belongs to the closure of a
pool when every one of its profiles already occurs. An exact operational
description of the greatest invariant price allows the operands of
each paid gate to be chosen from this closure.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n d s b δ : ℕ} {U V S T : Pool n} {p : Pool n → ℕ} {f : BooleanFunction n}

def profile (x : Fin d → BitString n) (S : Pool n) : Set (BitString d) :=
  (fun f => f ∘ x) '' S

def ProfileInvariant (d : ℕ) (p : Pool n → ℕ) : Prop :=
  ∀ S T, (∀ x : Fin d → BitString n, profile x S = profile x T) → p S = p T

def hull (d : ℕ) (S : Pool n) : Pool n :=
  {f | ∀ x : Fin d → BitString n, f ∘ x ∈ profile x S}

theorem mem_hull : f ∈ hull d S ↔ ∀ x : Fin d → BitString n, ∃ g ∈ S, g ∘ x = f ∘ x := Iff.rfl

theorem hull_extensive (d : ℕ) (S : Pool n) : S ⊆ hull d S := fun f h _ => ⟨f,h,rfl⟩

theorem hull_mono (d : ℕ) : Monotone (hull (n := n) d) :=
  fun _ _ hs _ h x => Set.image_mono hs (h x)

@[simp] theorem profile_hull (x : Fin d → BitString n) (S : Pool n) :
    profile x (hull d S) = profile x S := by
  apply Set.Subset.antisymm _ (Set.image_mono (hull_extensive d S))
  rintro _ ⟨_,hf,rfl⟩
  exact hf x

@[simp] theorem hull_hull (d : ℕ) (S : Pool n) : hull d (hull d S) = hull d S := by
  apply Set.Subset.antisymm _ (hull_extensive _ _)
  intro f h x
  rw [← profile_hull x S]
  exact h x

theorem profile_eq_iff :
    (∀ x : Fin d → BitString n, profile x S = profile x T) ↔ hull d S = hull d T := by
  constructor
  · intro h
    ext f
    simp only [hull,Set.mem_ofPred_eq,h]
  · intro h x
    rw [← profile_hull x S,h,profile_hull]

theorem ProfileInvariant.hull_eq (h : ProfileInvariant d p) (S : Pool n) :
    p (hull d S) = p S := h _ _ (fun x => profile_hull x S)

theorem hull_insert (h : S ⊆ hull d T) (f : BooleanFunction n) :
    insert f S ⊆ hull d (insert f T) :=
  Set.insert_subset (hull_extensive _ _ (Set.mem_insert _ _))
    (h.trans (hull_mono _ (Set.subset_insert _ _)))

inductive Trace (d : ℕ) : Pool n → ℕ → Prop where
  | start : Trace d (inputs n) 0
  | gate {U : Pool n} {s : ℕ} (h : Trace d U s) (o : Op)
      (v : Fin (signature.Arity o) → BooleanFunction n) (hv : ∀ j, v j ∈ hull d U) :
      Trace d (insert (applyGate o v) U) (s+1)

theorem Trace.card (h : Trace d U s) : U.toFinset.card ≤ n+s := by
  induction h with
  | start =>
    have he : (inputs n).toFinset =
        (univ.image (fun i (x : BitString n) => x i)) := by
      ext f
      rw [Set.mem_toFinset,mem_image]
      simp [inputs]
    rw [he,Nat.add_zero]
    exact card_image_le.trans (by simp)
  | @gate U s _ o v _ ih =>
    have he (V : Pool n) (h : V = insert (applyGate o v) U) :
        V.toFinset.card ≤ U.toFinset.card + 1 := by
      apply le_trans _ (card_insert_le (applyGate o v) U.toFinset)
      apply card_le_card
      intro f hf
      rw [Set.mem_toFinset,h,Set.mem_insert_iff] at hf
      rw [mem_insert,Set.mem_toFinset]
      exact hf
    exact (he _ rfl).trans (by omega)

theorem Trace.sound (h : Trace d U s) (hp : GateBudget p b) (hi : ProfileInvariant d p) :
    p (hull d U) ≤ s*b := by
  induction h with
  | start => simp [hi.hull_eq,hp.free]
  | @gate U s _ o v hv ih =>
    rw [hi.hull_eq,Nat.succ_mul]
    exact (hp.mono (Set.insert_subset_insert (hull_extensive d U))).trans
      ((hp.step _ o v hv).trans (Nat.add_le_add_right ih _))

theorem feasible (d : ℕ) (S : Pool n) (hs : poolCost S ≤ s) :
    ∃ U c, Trace d U c ∧ S ⊆ U ∧ c ≤ s := by
  induction s generalizing S with
  | zero =>
    have hh : ∃ c : Program signature n 0, S ⊆ available interpretation c := by
      rw [← Nat.eq_zero_of_le_zero hs]
      exact poolCost_spec _
    obtain ⟨c,hc⟩ := hh
    refine ⟨_,_,Trace.start,hc.trans ?_,le_rfl⟩
    cases c with
    | empty =>
      rintro _ ⟨w,rfl⟩
      cases w with
      | input j => exact ⟨j,rfl⟩
      | gate j => exact Fin.elim0 j
  | succ s ih =>
    obtain ⟨V,q,hv,hq,he⟩ := predecessor S hs
    obtain ⟨U,c,ht,hu,hh⟩ := ih V hv
    exact ⟨_,_,ht.gate q.op q.args (fun j => hull_extensive d U (hu (hq j))),
      he.trans (Set.insert_subset_insert hu),Nat.succ_le_succ hh⟩

def profileCost (d : ℕ) (S : Pool n) : ℕ :=
  sInf {s | ∃ U, Trace d U s ∧ S ⊆ hull d U}

theorem profileCost_spec (d : ℕ) (S : Pool n) :
    ∃ U, Trace d U (profileCost d S) ∧ S ⊆ hull d U := by
  obtain ⟨U,s,ht,hs,_⟩ := feasible d S le_rfl
  exact Nat.sInf_mem (s := {s | ∃ U, Trace d U s ∧ S ⊆ hull d U})
    ⟨_,U,ht,hs.trans (hull_extensive _ _)⟩

theorem profileCost_le (ht : Trace d U s) (hs : S ⊆ hull d U) : profileCost d S ≤ s :=
  Nat.sInf_le (s := {s | ∃ U, Trace d U s ∧ S ⊆ hull d U}) ⟨_,ht,hs⟩

theorem profileCost_mono (d : ℕ) : Monotone (profileCost (n := n) d) := by
  intro S T h
  obtain ⟨_,ht,hs⟩ := profileCost_spec d T
  exact profileCost_le ht (h.trans hs)

theorem profileCost_invariant (n d : ℕ) : ProfileInvariant d (profileCost (n := n) d) := by
  have he (S : Pool n) : profileCost d (hull d S) = profileCost d S := by
    obtain ⟨U,ht,hs⟩ := profileCost_spec d S
    exact le_antisymm (profileCost_le ht (by simpa using hull_mono d hs))
      (profileCost_mono d (hull_extensive d S))
  intro S T h
  rw [← he S,profile_eq_iff.mp h,he]

def profilePrice (n d : ℕ) : Price n where
  value := profileCost d
  mono := profileCost_mono d
  free := Nat.eq_zero_of_le_zero (profileCost_le Trace.start (hull_extensive _ _))
  step S o v hv := by
    obtain ⟨U,ht,hs⟩ := profileCost_spec d S
    exact profileCost_le (ht.gate o v (fun j => hs (hv j))) (hull_insert hs _)

theorem profile_greatest (hp : GateBudget p b) (hi : ProfileInvariant d p) (S : Pool n) :
    p S ≤ profileCost d S * b := by
  obtain ⟨U,ht,hs⟩ := profileCost_spec d S
  exact (hp.mono hs).trans (ht.sound hp hi)

theorem profile_ordinary (d : ℕ) (S : Pool n) : profileCost d S ≤ poolCost S :=
  greatest_price S (profilePrice n d)

theorem profile_ceiling (d : ℕ) (S : Pool n) (hn : 0 < n) :
    profileCost d S ≤ libraryCost n d := by
  obtain ⟨U,_,hc,hu⟩ := small_library n d hn
  have hs : S ⊆ hull d (U : Pool n) := fun f _ => mem_hull.mpr (hc f)
  apply (profileCost_mono d hs).trans
  rw [(profileCost_invariant n d).hull_eq]
  exact (profile_ordinary _ _).trans hu

end QGCT.Gap.Slices
