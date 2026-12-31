module

public import QGCT.Cycles.SatMasks

/-!
# Gluing partial input markings of the actual SAT table

The input channels use negative polarity. A positive joint count with
the output thus counts accepting witnesses where all marked bits are
zero. All witness labels remain unobserved.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace PrefixGeometry
open Cslib Cslib.Encoding Cslib.Complexity Cslib.Circuits.Boolean
open Turing.MultiTapeTM QGCT.Prefix

open Switching Switching.Profiles

variable {n r : ℕ}

def readout (f : Predicate n r) (u : Pair n r) : Option (Fin n) → Bool
  | none => f u.1 u.2
  | some i => !u.1 i

def hits (f : Predicate n r) (S : Finset (Fin n)) : ℕ :=
  jointCount (readout f) univ (insertNone S)

theorem joint_zero_iff {X L : Type*} (a : X → L → Bool) (U : Finset X) (S : Finset L) :
    jointCount a U S = 0 ↔ ∀ x ∈ U, ¬ ∀ j ∈ S, a x j = true := by
  rw [jointCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

theorem hits_zero_iff (f : Predicate n r) (S : Finset (Fin n)) :
    hits f S = 0 ↔ ∀ x w, (∀ j ∈ S, x j = false) → f x w = false := by
  rw [hits, joint_zero_iff]
  simp only [Prod.forall, mem_univ, true_implies, forall_mem_insertNone, readout, Bool.not_eq_true']
  grind

theorem forbidden_zero {S : Finset (Fin n)} (hs : forbidden S) :
    hits (rows sat n) S = 0 := by
  rw [hits_zero_iff]
  intro x w hx
  rcases hs with ⟨j,hj,h0⟩|⟨i,hi⟩
  · cases n with
    | zero => exact Fin.elim0 j
    | succ n =>
      have he : j = 0 := Fin.ext h0
      exact leading_false x (he ▸ hx j hj) w
  exact sat_support i x w (fun j hj => hx j (hi hj))

theorem hits_zero_of_subset {f : Predicate n r} {S T : Finset (Fin n)}
    (hs : S ⊆ T) (hz : hits f S = 0) : hits f T = 0 := by
  rw [hits_zero_iff] at hz ⊢
  exact fun x w hx => hz x w fun j hj => hx j (hs hj)

def matching (f g : Predicate n r) (S : Finset (Fin n)) :=
  Balanced (tables (readout f) (readout g)) (insertNone S)

def onMasks (g : Predicate n n) : Prop :=
  ∀ S ∈ masks n, matching (rows sat n) g S

variable {f g : Predicate n r} {S T : Finset (Fin n)}

theorem matching_mono (h : matching f g T) (hs : S ⊆ T) : matching f g S := by
  obtain ⟨π,hπ⟩ := h
  exact ⟨π, fun u i hi => hπ u i (insertNone.monotone hs hi)⟩

theorem hits_eq (h : matching f g S) : hits f S = hits g S :=
  count_of_balanced h Set.Subset.rfl

theorem hits_glue {v : Predicate n n} (h : onMasks v) (S : Finset (Fin n)) :
    hits (rows sat n) S = hits v S := by
  have hc (T : Finset (Fin n)) (ht : covered T) :
      hits (rows sat n) T = hits v T := by
    obtain ⟨U,hu,hs⟩ := ht
    exact hits_eq (matching_mono (h U hu) hs)
  rcases covered_or_forbidden S with hs|hs
  · exact hc S hs
  obtain ⟨T,hT,ht,hf⟩ := covered_obstruction hs
  exact (forbidden_zero hs).trans (hits_zero_of_subset hT
    ((hc T ht).symm.trans (forbidden_zero hf))).symm

theorem matching_of_hits (h : ∀ S, hits f S = hits g S) : matching f g univ := by
  have hc (U : Finset (Option (Fin n))) :
      jointCount (readout f) univ U = jointCount (readout g) univ U := by
    by_cases hn : none ∈ U
    · have := h (eraseNone U)
      rwa [hits,hits, insertNone_eraseNone, insert_eq_of_mem hn] at this
    unfold jointCount
    congr 1
    ext u
    simp only [mem_filter,mem_univ,true_and]
    apply forall_congr'
    rintro (_|i)
    · simp [hn]
    rfl
  obtain ⟨π,hπ⟩ := exists_equiv_of_jointCount_eq (readout f) (readout g) _
    Nat.lt_two_pow_self (fun U _ => hc U)
  exact ⟨π,fun u i _ => congrFun (hπ u) i⟩

theorem glue_masks (v : Predicate n n) : onMasks v ↔ matching (rows sat n) v univ :=
  ⟨fun h => matching_of_hits (hits_glue h), fun h S _ => matching_mono h (subset_univ S)⟩

theorem matching_iff (f g : Predicate n r) (S : Finset (Fin n)) :
    matching f g S ↔ ∃ π : Equiv.Perm (Pair n r), ∀ u,
      f u.1 u.2 = g (π u).1 (π u).2 ∧ ∀ j ∈ S, u.1 j = (π u).1 j := by
  constructor
  · rintro ⟨π,hπ⟩
    refine ⟨π, fun u => ⟨hπ u none none_mem_insertNone, fun j hj => ?_⟩⟩
    have he : (!u.1 j) = (!(π u).1 j) := hπ u _ (some_mem_insertNone.mpr hj)
    simpa using he
  rintro ⟨π,hπ⟩
  refine ⟨π, fun u i hi => ?_⟩
  cases i with
  | none => exact (hπ u).1
  | some i => exact congrArg Bool.not ((hπ u).2 i (some_mem_insertNone.mp hi))

theorem same_inputs (h : matching f g univ) :
    ∃ π : Equiv.Perm (Pair n r), ∀ x w,
      (π (x,w)).1 = x ∧ f x w = g x (π (x,w)).2 := by
  obtain ⟨π,hπ⟩ := (matching_iff f g univ).mp h
  refine ⟨π, fun x w => ?_⟩
  have he : (π (x,w)).1 = x := funext fun j => ((hπ (x,w)).2 j (mem_univ j)).symm
  exact ⟨he, (hπ (x,w)).1.trans (congrArg (fun u => g u (π (x,w)).2) he)⟩

theorem same_answers (h : matching f g univ) (x : BitString n) :
    (∃ w, f x w = true) ↔ ∃ w, g x w = true := by
  obtain ⟨π,hπ⟩ := same_inputs h
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨_,(hπ x w).2.symm.trans hw⟩
  rintro ⟨w,hw⟩
  obtain ⟨⟨y,v⟩,he⟩ := π.surjective (x,w)
  have hy := hπ y v
  rw [he] at hy
  change x = y ∧ f y v = g y w at hy
  exact ⟨v, hy.1.symm ▸ hy.2.trans (hy.1 ▸ hw)⟩

theorem same_counts (h : matching f g univ) (x : BitString n) :
    (univ.filter fun w => f x w = true).card =
      (univ.filter fun w => g x w = true).card := by
  obtain ⟨π,hπ⟩ := same_inputs h
  have hi : Function.Injective (fun w => (π (x,w)).2) := by
    intro w v he
    exact congrArg Prod.snd (π.injective (Prod.ext
      ((hπ x w).1.trans (hπ x v).1.symm) he))
  let e := Equiv.ofBijective _ hi.bijective_of_finite
  apply Finset.card_equiv e
  intro w
  simp only [mem_filter,mem_univ,true_and]
  exact iff_of_eq (congrArg (· = true) (hπ x w).2)

variable {D : Description} {m : ℕ}

theorem prefix_answers (hd : D.length = Polynomial.X)
    (h : ∀ n ≤ m, onMasks (rows D n)) (x : List Bool) (hx : x.length ≤ m) :
    x ∈ sat.language ↔ x ∈ D.language := by
  have he := same_answers ((glue_masks _).mp (h _ hx)) x.get
  rw [← short_accepts sat_length, ← short_accepts hd, List.ofFn_get] at he
  exact he

theorem prefix_fits (hd : D.length = Polynomial.X)
    (h : ∀ n ≤ m, onMasks (rows D n)) (c l : ℕ) (hl : l ≤ m) :
    Fits sat c l ↔ Fits D c l := by
  apply exists_congr
  intro i
  unfold Matches
  exact forall_congr' fun x => forall_congr' fun hx =>
    iff_congr Iff.rfl (prefix_answers hd h x (hx.trans hl))

theorem prefix_grid (hd : D.length = Polynomial.X)
    (h : ∀ n ≤ m, onMasks (rows D n)) (K : Type*) [Field K] (c : ℕ) :
    grid sat c m K = grid D c m K := by
  ext i j
  simp only [grid, Matrix.of_apply,
    prefix_fits hd h i.val j.val (Nat.le_of_lt_succ j.isLt)]

theorem prefix_cutoff (hd : D.length = Polynomial.X)
    (h : ∀ n ≤ m, onMasks (rows D n)) :
    cutoff sat m = cutoff D m := by
  apply le_antisymm
  · exact (cutoff_le _ _ _).mpr ((prefix_fits hd h _ m le_rfl).mpr (at_cutoff D m))
  exact (cutoff_le _ _ _).mpr ((prefix_fits hd h _ m le_rfl).mp (at_cutoff sat m))

theorem grid_of_width (hd : D.length = Polynomial.X)
    (h : ∀ n ≤ m, ∀ S : Finset (Fin n), S.card ≤ max 3 (2*n/3) →
      matching (rows sat n) (rows D n) S) (K : Type*) [Field K] (c : ℕ) :
    grid sat c m K = grid D c m K :=
  prefix_grid hd (fun n hn S hs => h n hn S (width_masks hs)) K c

end PrefixGeometry

end QGCT.Cycles
