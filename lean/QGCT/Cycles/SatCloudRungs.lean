module

public import QGCT.Cycles.SatCloudSemantic

/-!
# The next comparison step under simultaneous paired constraints

At each sufficiently long length there are many possible departures from
the exact SAT prefixes. Each nonempty choice forces its own clocked
index, different even from those at other lengths. The statement is
about perturbed continuations. It leaves the unperturbed endpoint open.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace CloudGeometry

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity

variable {n d p q k r : ℕ} {f : Word → Bool}


namespace Suffix
open QGCT.Deletion (formula parse clause lit semantics)
variable {I : Type} {b m t : ℕ}

namespace Cut
open QGCT.Catalog.Split (Name number number_inj number_length reject accept)
variable {x y P : Word} {a s j L M : ℕ} {c : Bool}

namespace Layout
open Line
variable {K : Type*} [Field K] {φ : Bool → K} {η : Rate}

variable {σ : Equiv.Perm (Fin n)}

namespace Replay
open QGCT.Cycles.Switching QGCT.Cycles.PrefixGeometry.Orientation
open QGCT.Prefix (cutoff cutoff_mono cutoff_le)
open Cslib.Complexity.UniformDiagonalization

variable {D E : Description} {N B : ℕ}

def starting := max 100 ((encCNF missing).length+639)

abbrev Address (N : ℕ) := Name (deficit (N+1))
abbrev Choice (N : ℕ) := Finset (Address N)

/-- Outside the prefix, a complete negative family on which the model
accepts every address. -/
theorem outside (hN : starting ≤ N) : Exceptions (model N) (N+1) :=
  mistakes (lt_of_le_of_lt (max_le ((le_max_left ..).trans hN) le_rfl)
    (Nat.lt_succ_self N)) ((le_max_right ..).trans (hN.trans (Nat.le_succ _)))

def row (hN : starting ≤ N) := (outside hN).choose

theorem row_injective (hN : starting ≤ N) : Function.Injective (row hN) :=
  (outside hN).choose_spec.1

theorem row_length (hN : starting ≤ N) (i : Address N) :
    (row hN i).length = N+1 :=
  ((outside hN).choose_spec.2 i).1

theorem row_no (hN : starting ≤ N) (i : Address N) : row hN i ∉ sat.language :=
  ((outside hN).choose_spec.2 i).2.2.2

theorem row_yes (hN : starting ≤ N) (i : Address N) : row hN i ∈ (model N).language :=
  ((outside hN).choose_spec.2 i).2.2.1

theorem row_free (hN : starting ≤ N) (i : Address N) :
    ¬cover screen (max 100 N) (row hN i) = true := by
  have he := row_yes hN i
  rw [model,preserve,adjusted_mem sat_length] at he
  exact fun h => row_no hN i (he h)

/-- A continuation is accurate on the old prefix but may choose its
own soundness failures on the next exact-length family. -/
structure Continuation (hN : starting ≤ N) (A : Choice N) (D : Description) : Prop where
  keeps : Keeps screen N D
  cheap : PrefixGeometry.Orientation.Bounded D
  contains : ∀ x, x ∈ sat.language → x ∈ D.language
  selects : ∀ i, row hN i ∈ D.language ↔ i ∈ A

theorem realize (hN : starting ≤ N) (A : Choice N) :
    ∃ D : Description, Continuation hN A D := by
  let T := row hN '' {i | i ∉ A}
  have ht : T.Finite := (Set.finite_range (row hN)).subset (Set.image_subset_range _ _)
  obtain ⟨g,hg,he⟩ := ht.mem_P (enc := encBits)
  have hno (x : Word) (h : g x = true) : x ∉ sat.language := by
    obtain ⟨i,_,rfl⟩ := (he x).mpr h
    exact row_no hN i
  let R := fun x => screen x || g x
  have hR : Legal R := screen_poly.bool_or' hg
  have hm : ∃ L ∈ Cslib.Complexity.P encBits, Extends sat R L := by
    obtain ⟨p,hp,hp'⟩ := simple_poly
    refine ⟨{x | p x && !g x},⟨_,hp.bool_and' (ComputableInPolyTime.bool_not.comp hg),
      fun _ => Iff.rfl⟩,?_⟩
    intro x hx
    by_cases hs : g x = true
    · simp [hs,hno _ hs]
    have h : screen x = true := (Bool.or_eq_true _ _ |>.mp hx).resolve_right hs
    simpa [Bool.eq_false_iff.mpr hs,← hp'] using screen_extends x h
  let D := preserve hR (max 100 N)
  have hk := preserved hR N
  refine ⟨D,⟨hk.length,fun x hx => hk.promise x (by simp [R,hx]),hk.single,
    hk.first,hk.pairs,hk.orbit⟩,
    (PrefixGeometry.Orientation.bounded_iff _).mpr ((preserve_poly ..).mpr hm),?_,?_⟩
  · intro x hx
    unfold D
    rw [preserve,adjusted_mem sat_length]
    exact fun _ => hx
  intro i
  have hr : g (row hN i) = true ↔ i ∉ A := by
    rw [← he]
    exact (row_injective hN).mem_set_image
  unfold D
  rw [preserve,adjusted_mem sat_length]
  have hf := row_free hN i
  simp only [cover_iff,not_or] at hf
  simp [row_no hN i,cover_iff,R,hr,hf]

variable {hN : starting ≤ N} {A A' : Choice N}

theorem Continuation.before (h : Continuation hN A D) (hx : x.length ≤ N) :
    x ∈ D.language ↔ x ∈ sat.language := by
  rw [D.accepts,sat.accepts,h.keeps.length,sat_length]
  simp only [h.keeps.first x hx]

theorem Continuation.initial (h : Continuation hN A D) (hm : m ≤ N) :
    QGCT.Prefix.cutoff D m = QGCT.Prefix.cutoff sat m :=
  PrefixGeometry.same_prefix_cutoff h.keeps.length sat_length
    (fun x w hx _ => h.keeps.first x (hx.trans hm) w)

theorem Continuation.floor (h : Continuation hN A D) :
    QGCT.Prefix.cutoff sat N ≤ QGCT.Prefix.cutoff D (N+1) :=
  (h.initial le_rfl).symm.le.trans (QGCT.Prefix.cutoff_mono D (Nat.le_succ N))

theorem Continuation.different (h : Continuation hN A D) (ha : A.Nonempty) :
    ∃ x : Word, x.length = N+1 ∧ x ∈ D.language ∧ x ∉ sat.language := by
  obtain ⟨i,hi⟩ := ha
  exact ⟨_,row_length hN i,(h.selects i).mpr hi,row_no hN i⟩

theorem Continuation.separated (h : Continuation hN A D) (h' : Continuation hN A' E)
    (hd : Matches D (N+1) j) (he : Matches E (N+1) j) : A = A' := by
  ext i
  rw [← h.selects,← h'.selects,← hd _ (row_length hN i).le,
    ← he _ (row_length hN i).le]

theorem Continuation.one_length (h : Continuation hN A D) (ha : A.Nonempty)
    {hM : starting ≤ M} {B : Choice M} (h' : Continuation hM B E)
    (hlt : N < M) (hd : Matches D (N+1) j) (he : Matches E (M+1) j) : False := by
  obtain ⟨x,hx,hy,hz⟩ := h.different ha
  exact hz ((h'.before (hx.le.trans hlt)).mp ((he x (by omega)).mp ((hd x hx.le).mpr hy)))

theorem Continuation.lost (h : Continuation hN A D) (ha : A.Nonempty)
    (hd : Matches D (N+1) j) (hm : N < m) : ¬Matches sat m j := by
  obtain ⟨x,hx,hy,hz⟩ := h.different ha
  exact fun he => hz ((he x (hx.le.trans hm)).mp ((hd x hx.le).mpr hy))

theorem incumbent (D : Description) (m : ℕ) : Matches D m (QGCT.Prefix.cutoff D m-1) := by
  obtain ⟨i,hi⟩ := at_cutoff D m
  have ht : QGCT.Prefix.cutoff D m ≤ i.val+1 :=
    (QGCT.Prefix.cutoff_le D _ _).mpr ⟨⟨i.val,Nat.lt_succ_self _⟩,hi⟩
  have he : QGCT.Prefix.cutoff D m-1 = i.val := by omega
  rwa [he]

theorem Continuation.forbidden (h : Continuation hN A D) (ha : A.Nonempty)
    (hm : N < m) : QGCT.Prefix.cutoff D (N+1) ≠ QGCT.Prefix.cutoff sat m := by
  intro he
  have hd := incumbent D (N+1)
  rw [he] at hd
  exact h.lost ha hd hm (incumbent sat m)

theorem Continuation.or_step (h : Continuation hN A D) (ha : A.Nonempty) :
    QGCT.Prefix.cutoff sat N < QGCT.Prefix.cutoff sat (N+1) ∨
    QGCT.Prefix.cutoff D N < QGCT.Prefix.cutoff D (N+1) := by
  have hs := h.forbidden ha (show N < N+1 from Nat.lt_succ_self N)
  rw [h.initial le_rfl]
  have hs' := QGCT.Prefix.cutoff_mono sat (show N ≤ N+1 from Nat.le_succ N)
  have hd := h.floor
  omega

theorem Continuation.missing (h : Continuation hN A D) (ha : A.Nonempty)
    (hstep : QGCT.Prefix.cutoff sat N < QGCT.Prefix.cutoff D (N+1)) :
    QGCT.Prefix.cutoff D (N+1) ∉ Set.range (QGCT.Prefix.cutoff sat) := by
  rintro ⟨m,hm⟩
  rcases le_or_gt m N with ht|ht
  · exact hstep.not_ge (hm ▸ QGCT.Prefix.cutoff_mono sat ht)
  exact h.forbidden ha ht hm.symm

/-- A recorded event specifies a previous prefix length and a nonempty
set of negative formulas accepted at the following exact length. -/
structure Departure (minimum : ℕ) (α : ℕ → Type) where
  level : ℕ
  large : minimum ≤ level
  answer : Finset (α level)
  some : answer.Nonempty

abbrev Event := Departure starting Address

namespace Event

/-- No assumptions on the program away from the previous prefix and
the distinguished negative formulas. -/
def Reports (e : Event) (j : ℕ) : Prop :=
  Matches sat e.level j ∧ ∀ i, row e.large i ∈ QGCT.Uniform.Search.base j ↔ i ∈ e.answer

variable {e u : Event}

theorem Reports.expired (h : e.Reports j) (ht : e.level < m) :
    ¬ Matches sat m j := by
  obtain ⟨i,hi⟩ := e.some
  exact fun h' => row_no e.large i
    ((h' _ ((row_length e.large i).le.trans ht)).mp ((h.2 i).mpr hi))

theorem Reports.unique (h : e.Reports j) (h' : u.Reports j) : e = u := by
  have hl : e.level = u.level := by
    rcases lt_trichotomy e.level u.level with he|he|he
    · exact False.elim (h.expired he h'.1)
    · exact he
    · exact False.elim (h'.expired he h.1)
  rcases e with ⟨N,hN,A,ha⟩
  rcases u with ⟨M,hM,B,hb⟩
  change N = M at hl
  subst M
  have he : A = B := by
    ext i
    exact (h.2 i).symm.trans (h'.2 i)
  subst B
  rfl

def visible (B : ℕ) := {e : Event // ∃ i : Fin B, e.Reports i.val}

def code (B : ℕ) (e : visible B) : Fin B := e.property.choose

theorem code_injective (B : ℕ) : Function.Injective (code B) := by
  intro e u he
  have h : e.val.Reports (code B e).val := e.property.choose_spec
  rw [he] at h
  exact Subtype.ext (h.unique u.property.choose_spec)

/-- One common budget across *all* levels, even allowing one program
to compete at as many levels as it can reach. -/
theorem quota (B : ℕ) : Nat.card (visible B) ≤ B := by
  simpa using Nat.card_le_card_of_injective (code B) (code_injective B)

open Filter

theorem escaped (B : ℕ) :
    ∀ᶠ N in atTop, ∀ (e : Event), e.level = N → ∀ i : Fin B, ¬e.Reports i.val := by
  let _ := Fintype.ofInjective (code B) (code_injective B)
  filter_upwards [eventually_gt_atTop (univ.sup fun u : visible B => u.val.level)]
    with N hN e he i h
  let u : visible B := ⟨e,i,h⟩
  exact hN.not_ge (he ▸ le_sup (f := fun t : visible B => t.val.level) (mem_univ u))

end Event

theorem Continuation.reports (h : Continuation hN A D) (ha : A.Nonempty)
    (hd : Matches D (N+1) j) : Event.Reports ⟨N,hN,A,ha⟩ j := by
  refine ⟨fun x hx => (hd _ (hx.trans (Nat.le_succ N))).trans (h.before hx),fun i => ?_⟩
  exact (hd _ (row_length hN i).le).trans (h.selects i)

namespace Event

/-- A bounded-table verifier for the indicated departure. -/
def branch (e : Event) := (realize e.large e.answer).choose

theorem valid (e : Event) : Continuation e.large e.answer e.branch :=
  (realize e.large e.answer).choose_spec

def budget (e : Event) := QGCT.Prefix.cutoff e.branch (e.level+1)

theorem reports (e : Event) : e.Reports (e.budget-1) :=
  e.valid.reports e.some (incumbent e.branch (e.level+1))

theorem budget_injective : Function.Injective budget := by
  intro e u he
  have hr := e.reports
  rw [he] at hr
  exact hr.unique u.reports

/-- A competing threshold seen anywhere in the SAT table must have
already been attained by the old SAT prefix. -/
theorem returned (e : Event) :
    e.budget ∈ Set.range (QGCT.Prefix.cutoff sat) ↔
    e.budget = QGCT.Prefix.cutoff sat e.level := by
  refine ⟨fun h => le_antisymm (le_of_not_gt fun ht => e.valid.missing e.some ht h)
    e.valid.floor,fun h => ⟨e.level,h.symm⟩⟩

/-- For fixed previous length, the event's next threshold must be missing
from the entire SAT table, apart from at most one possible event. -/
theorem unique_return {e u : Event} (hl : e.level = u.level)
    (he : e.budget ∈ Set.range (QGCT.Prefix.cutoff sat))
    (hu : u.budget ∈ Set.range (QGCT.Prefix.cutoff sat)) : e = u :=
  budget_injective (by rw [e.returned.mp he,u.returned.mp hu,hl])

open Filter

/-- Uniformly over *all* choices of bounded-table continuation, the new
minimum tends to infinity with the length of the prescribed prefix. -/
theorem all_costly (B : ℕ) : ∀ᶠ N in atTop, ∀ (hN : starting ≤ N)
    (A : Choice N) (D : Description), A.Nonempty → Continuation hN A D →
    B < QGCT.Prefix.cutoff D (N+1) := by
  filter_upwards [escaped B] with N h hN A D ha hc
  apply lt_of_not_ge
  intro ht
  obtain ⟨i,hi⟩ := (QGCT.Prefix.cutoff_le D _ _).mp ht
  exact h ⟨N,hN,A,ha⟩ rfl i (hc.reports ha hi)

end Event

/-- The one step criterion for the actual SAT column. -/
theorem step_iff (N : ℕ) :
    QGCT.Prefix.cutoff sat N < QGCT.Prefix.cutoff sat (N+1) ↔
    ¬ Matches sat (N+1) (QGCT.Prefix.cutoff sat N-1) := by
  have hp := QGCT.Prefix.cutoff_pos sat N
  refine ⟨fun ht h => ht.not_ge ((QGCT.Prefix.cutoff_le sat _ _).mpr
    ⟨⟨_,Nat.sub_lt hp Nat.one_pos⟩,h⟩),fun h => ?_⟩
  apply lt_of_le_of_ne (QGCT.Prefix.cutoff_mono sat (Nat.le_succ N))
  intro ht
  exact h (ht.symm ▸ incumbent sat (N+1))

namespace Event

def layer (N : ℕ) := (univ : Finset (Choice N)).erase ∅

def launch (hN : starting ≤ N) (A : layer N) : Event :=
  ⟨N,hN,A.val,ne_empty_iff_nonempty.mp (mem_erase.mp A.property).1⟩

def menu (hN : starting ≤ N) : Finset Event := (layer N).attach.image (launch hN)

theorem menu_level {e : Event} (he : e ∈ menu hN) : e.level = N := by
  obtain ⟨_,_,rfl⟩ := mem_image.mp he
  rfl

theorem menu_card (hN : starting ≤ N) :
    (menu hN).card = 2^(2^deficit (N+1))-1 := by
  have hi : Function.Injective (launch hN) := by
    intro A B h
    have hh : (⟨N,hN,A.val,_⟩ : Event) = ⟨N,hN,B.val,_⟩ := h
    cases A
    cases B
    simp only [Departure.mk.injEq,heq_eq_eq,true_and] at hh
    exact Subtype.ext hh
  rw [menu,card_image_of_injective _ hi,card_attach,layer,card_erase_of_mem (mem_univ _)]
  simp [Choice,Address,Name,Fintype.card_finset]

def offGrid (hN : starting ≤ N) :=
  (menu hN).filter fun e => e.budget ∉ Set.range (QGCT.Prefix.cutoff sat)

theorem absent {e : Event} (he : e ∈ offGrid hN) :
    e.budget ∉ Set.range (QGCT.Prefix.cutoff sat) := (mem_filter.mp he).2

theorem abundance (hN : starting ≤ N) :
    2^(2^deficit (N+1))-2 ≤ (offGrid hN).card := by
  let p := fun e : Event => e.budget ∈ Set.range (QGCT.Prefix.cutoff sat)
  have hh : ((menu hN).filter p).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro a ha b hb
    obtain ⟨ha,ha'⟩ := mem_filter.mp ha
    obtain ⟨hb,hb'⟩ := mem_filter.mp hb
    exact unique_return ((menu_level ha).trans (menu_level hb).symm) ha' hb'
  have ht : ((menu hN).filter p).card + (offGrid hN).card = (menu hN).card :=
    card_filter_add_card_filter_not p
  rw [menu_card] at ht
  omega

theorem exact_on_plateau (hN : starting ≤ N)
    (hp : QGCT.Prefix.cutoff sat N = QGCT.Prefix.cutoff sat (N+1)) :
    (offGrid hN).card = 2^(2^deficit (N+1))-1 := by
  suffices h : offGrid hN = menu hN by rw [h,menu_card]
  refine filter_true_of_mem ?_
  intro e he hr
  have hl := menu_level he
  have h' := e.returned.mp hr
  exact e.valid.forbidden e.some (show e.level < N+1 by omega) (by
    change e.budget = _
    rw [h',hl,hp])

end Event

namespace Event

variable (T : Finset Event) (C M : ℕ)

/-- Append a column for each chosen continuation, at its first departure.
The original SAT table remains intact on the left. -/
def joined (K : Type*) [Field K] :
    Matrix (Fin (C+1)) (Fin (M+1) ⊕ ↥T) K :=
  Matrix.fromCols (grid sat C M K) (.of fun i e =>
    if Fits e.val.branch i.val (e.val.level+1) then 1 else 0)

def threshold : (Fin (M+1) ⊕ ↥T) → ℕ
  | .inl j => QGCT.Prefix.cutoff sat j.val
  | .inr e => e.val.budget

theorem entry (i : Fin (C+1)) (j : Fin (M+1) ⊕ ↥T) :
    joined T C M K i j = if threshold T M j ≤ i.val then 1 else 0 := by
  cases j with
  | inl j => exact QGCT.Prefix.entry sat C M K i j
  | inr e => simp only [joined,fromCols_apply_inr,of_apply,threshold,budget,
      QGCT.Prefix.cutoff_le]

def active := T.filter fun e => e.budget ≤ C

def levels := seen sat C M ∪ (active T C).image budget

theorem mem_levels (a : ℕ) :
    a ∈ levels T C M ↔ a ≤ C ∧ ∃ j, threshold T M j = a := by
  simp only [levels,mem_union,QGCT.Prefix.mem_seen,mem_image,active,mem_filter]
  constructor
  · rintro (⟨⟨j,hj,rfl⟩,hc⟩|⟨e,⟨he,hc⟩,rfl⟩)
    · exact ⟨hc,.inl ⟨j,Nat.lt_succ_of_le hj⟩,rfl⟩
    · exact ⟨hc,.inr ⟨e,he⟩,rfl⟩
  rintro ⟨hc,j,rfl⟩
  cases j with
  | inl j => exact .inl ⟨⟨j.val,Nat.le_of_lt_succ j.isLt,rfl⟩,hc⟩
  | inr e => exact .inr ⟨e.val,⟨e.property,hc⟩,rfl⟩

/-- Rank counts distinct affordable thresholds. Repeated columns and
zero columns carry no additional charge over any field. -/
theorem comparison_rank {I : Type} [Fintype I] (f : I → ℕ)
    (S : Finset ℕ) (W : Matrix (Fin (C+1)) I K)
    (hS : ∀ a, a ∈ S ↔ a ≤ C ∧ ∃ j, f j = a)
    (hw : ∀ i j, W i j = if f j ≤ i.val then 1 else 0) :
    W.rank = S.card := by
  apply le_antisymm
  · let U : Matrix (Fin (C+1)) (S) K :=
      .of fun i t => if t.val ≤ i.val then 1 else 0
    let V : Matrix (S) I K :=
      .of fun t j => if t.val = f j then 1 else 0
    have hf : W = U * V := by
      ext i j
      rw [hw,Matrix.mul_apply]
      by_cases hj : f j ≤ C
      · let t : S :=
          ⟨_,(hS _).mpr ⟨hj,j,rfl⟩⟩
        rw [Finset.sum_eq_single_of_mem t (mem_univ t)]
        · simp [U,V,t]
        · intro s _ hs
          have hn : s.val ≠ f j := fun h => hs (Subtype.ext h)
          simp [V,hn]
      · rw [ite_eq_right (fun h => hj (h.trans (Nat.le_of_lt_succ i.isLt)))]
        symm
        apply Finset.sum_eq_zero
        intro t _
        have hn : t.val ≠ f j :=
          fun h => hj (h ▸ ((hS _).mp t.property).1)
        simp [V,hn]
    rw [hf]
    exact (rank_mul_le_left U V).trans (by simpa using rank_le_card_width U)
  let r : S → Fin (C+1) :=
    fun a => ⟨_,Nat.lt_succ_of_le ((hS _).mp a.property).1⟩
  have hh (a : S) : ∃ j, f j = a.val :=
    ((hS _).mp a.property).2
  choose s hs using hh
  let Y := (W).submatrix r s
  have hy (a b : S) : Y a b = if b ≤ a then 1 else 0 := by
    rw [show Y a b = W (r a) (s b) by rfl,hw,hs]
    rfl
  have ht : Y.IsLowerTriangular := by
    intro a b he
    exact (hy a b).trans (ite_eq_right (not_le_of_gt (show a < b from he)))
  have hu : IsUnit Y := by
    rw [isUnit_iff_isUnit_det,det_of_isLowerTriangular _ ht]
    have hone (a : S) : Y a a = 1 := (hy a a).trans (ite_eq_left le_rfl)
    simp only [hone, prod_const_one, isUnit_one]
  have hr := Y.rank_of_isUnit hu
  rw [Fintype.card_coe] at hr
  rw [← hr]
  exact rank_submatrix_le_of_finite_width _ r s

theorem joined_rank (K : Type*) [Field K] :
    (joined T C M K).rank = (levels T C M).card := by
  exact comparison_rank C (threshold T M) _ _ (mem_levels T C M) (entry T C M)

end Event

namespace Event

variable (T : Finset Event) (C M : ℕ)

theorem add_rank (K : Type*) [Field K]
    (ht : ∀ e ∈ T, e.budget ∉ Set.range (QGCT.Prefix.cutoff sat)) :
    (joined T C M K).rank = (grid sat C M K).rank + (active T C).card := by
  have hd : Disjoint (seen sat C M) ((active T C).image budget) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨e,he,rfl⟩ := mem_image.mp hb
    obtain ⟨j,_,hj⟩ := ((QGCT.Prefix.mem_seen sat C M).mp ha).1
    exact ht e (mem_filter.mp he).1 ⟨j,hj⟩
  rw [joined_rank,levels,card_union_of_disjoint hd,
    card_image_of_injective _ budget_injective,grid_rank]

theorem charge (K : Type*) [Field K]
    (ht : ∀ e ∈ T, e.budget ∉ Set.range (QGCT.Prefix.cutoff sat)) :
    (grid sat C M K).rank + (active T C).card ≤ C := by
  rw [← add_rank T C M K ht, joined_rank]
  have hs : levels T C M ⊆ Icc 1 C := by
    intro a ha
    obtain ⟨hc,j,rfl⟩ := (mem_levels T C M a).mp ha
    refine mem_Icc.mpr ⟨?_,hc⟩
    cases j with
    | inl j => exact QGCT.Prefix.cutoff_pos sat j.val
    | inr e => exact QGCT.Prefix.cutoff_pos e.val.branch (e.val.level+1)
  simpa using card_le_card hs

/-- Finite collections of lengths contribute independently. -/
def pile (H : Finset {N : ℕ // starting ≤ N}) := H.biUnion fun n => offGrid n.property

theorem pile_absent (H : Finset {N : ℕ // starting ≤ N}) :
    ∀ e ∈ pile H, e.budget ∉ Set.range (QGCT.Prefix.cutoff sat) := by
  intro e he
  obtain ⟨n,_,hn⟩ := mem_biUnion.mp he
  exact absent hn

theorem pile_card (H : Finset {N : ℕ // starting ≤ N}) :
    ∑ n ∈ H, (2^(2^deficit (n.val+1))-2) ≤ (pile H).card := by
  have hd : (H : Set {N : ℕ // starting ≤ N}).PairwiseDisjoint
      (fun n => offGrid n.property) := by
    intro n _ m _ hn
    refine Finset.disjoint_left.mpr ?_
    intro e he he'
    exact hn (Subtype.ext ((menu_level (mem_filter.mp he).1).symm.trans
      (menu_level (mem_filter.mp he').1)))
  rw [pile,card_biUnion hd]
  exact sum_le_sum fun n _ => abundance n.property

theorem independent (H : Finset {N : ℕ // starting ≤ N}) (K : Type*) [Field K]
    (hh : (pile H).sup budget ≤ C) :
    (grid sat C M K).rank + ∑ n ∈ H, (2^(2^deficit (n.val+1))-2) ≤
      (joined (pile H) C M K).rank ∧
    (joined (pile H) C M K).rank ≤ C := by
  rw [add_rank _ _ _ _ (pile_absent H)]
  refine ⟨?_,charge _ _ _ _ (pile_absent H)⟩
  have he : active (pile H) C = pile H :=
    filter_true_of_mem (fun _ h => (le_sup (f := budget) h).trans hh)
  rw [he]
  exact Nat.add_le_add_left (pile_card H) _

end Event

/-! ## All possible next answers, with the actual clocked indices

Here the restriction to paired data is removed. The parent column is
always repeated exactly once among all its children. We track which
child repeats the parent, separately from the rank of the whole family.
-/

namespace AllAnswers

abbrev Answer (N : ℕ) := (Fin (N+1) → Bool) → Bool

def bits (L : Set Word) (N : ℕ) : Answer N :=
  fun v => decide (List.ofFn v ∈ L)

def Pass (D : Description) (N : ℕ) (A : Answer N) (i : ℕ) :=
  Matches D N i ∧ bits (QGCT.Uniform.Search.base i) N = A

variable {A A' : Answer N}

theorem exists_pass (D : Description) (N : ℕ) (A : Answer N) : ∃ i, Pass D N A i := by
  let S := {x | x ∈ D.language ∧ x.length ≤ N} ∪ List.ofFn '' {v | A v = true}
  have hf : {x | x ∈ D.language ∧ x.length ≤ N}.Finite :=
    (Set.finite_range (QGCT.Prefix.word N)).subset (by
      intro x h
      exact QGCT.Prefix.includes N x h.2)
  have hs : S.Finite :=
    hf.union ((Set.finite_range List.ofFn).subset (Set.image_subset_range _ _))
  obtain ⟨i,hi⟩ := QGCT.Uniform.Search.exhaustive hs.mem_P
  refine ⟨i,?_,?_⟩
  · intro x hx
    rw [hi]
    refine ⟨?_,fun h => Or.inl ⟨h,hx⟩⟩
    rintro (h|⟨v,_,rfl⟩)
    · exact h.1
    simp at hx
  funext v
  rw [hi]
  have he : List.ofFn v ∈ S ↔ A v = true := by
    refine ⟨?_,fun h => Or.inr ⟨v,h,rfl⟩⟩
    rintro (h|⟨u,hu,he⟩)
    · have hf := h.2
      simp at hf
    exact (List.ofFn_injective he) ▸ hu
  apply Bool.eq_iff_iff.mpr
  simpa only [bits,decide_eq_true_eq] using he

/-- First budget for one prescribed answer slice above a fixed prefix. -/
def cost (D : Description) (N : ℕ) (A : Answer N) :=
  Nat.find (exists_pass D N A) + 1

theorem first (D : Description) (N : ℕ) (A : Answer N) :
    Pass D N A (cost D N A - 1) := by
  rw [cost,Nat.add_sub_cancel]
  exact Nat.find_spec (exists_pass D N A)

theorem cost_le (h : Pass D N A j) : cost D N A ≤ j+1 :=
  Nat.add_le_add_right (Nat.find_min' (exists_pass D N A) h) 1

theorem cost_injective (D : Description) (N : ℕ) : Function.Injective (cost D N) := by
  intro A B he
  have h := (first D N A).2
  rw [he] at h
  exact h.symm.trans (first D N B).2

theorem prefix_le (h : Matches D N j) : QGCT.Prefix.cutoff D N ≤ j+1 :=
  (QGCT.Prefix.cutoff_le D _ _).mpr ⟨⟨j,Nat.lt_succ_self _⟩,h⟩

theorem extends_prefix (D : Description) (N : ℕ) (A : Answer N) :
    QGCT.Prefix.cutoff D N ≤ cost D N A := by
  have h := prefix_le (first D N A).1
  unfold cost at *
  omega

theorem next_iff (D : Description) (N j : ℕ) :
    Matches D (N+1) j ↔ Pass D N (bits D.language N) j := by
  constructor
  · intro h
    refine ⟨QGCT.Prefix.restrict _ _ h (Nat.le_succ N),?_⟩
    funext v
    apply Bool.eq_iff_iff.mpr
    simp only [bits,decide_eq_true_eq]
    exact h _ List.length_ofFn.le
  rintro ⟨h,he⟩ x hx
  rcases le_or_gt x.length N with hl|hl
  · exact h _ hl
  have hr : ∀ n, x.length = n → ∃ v : Fin n → Bool, List.ofFn v = x := by
    rintro _ rfl
    exact ⟨_,List.ofFn_get x⟩
  obtain ⟨v,rfl⟩ := hr (N+1) (by omega)
  have ht := Bool.eq_iff_iff.mp (congrFun he v)
  simp only [bits,decide_eq_true_eq] at ht
  exact ht

theorem true_cost (D : Description) (N : ℕ) :
    cost D N (bits D.language N) = QGCT.Prefix.cutoff D (N+1) := by
  have hp := QGCT.Prefix.cutoff_pos D (N+1)
  have hh := cost_le ((next_iff D N _).mp (incumbent D (N+1)))
  have hl := prefix_le ((next_iff D N _).mpr (first D N _))
  unfold cost at *
  omega

def repeated (D : Description) (N : ℕ) :=
  bits (QGCT.Uniform.Search.base (QGCT.Prefix.cutoff D N-1)) N

theorem repeated_cost (D : Description) (N : ℕ) :
    cost D N (repeated D N) = QGCT.Prefix.cutoff D N := by
  have hp := QGCT.Prefix.cutoff_pos D N
  refine le_antisymm ?_ (extends_prefix ..)
  exact (cost_le (show Pass D N (repeated D N) _ from
    ⟨incumbent D N,rfl⟩)).trans (by omega)

theorem strict_iff (D : Description) (N : ℕ) :
    QGCT.Prefix.cutoff D N < QGCT.Prefix.cutoff D (N+1) ↔
    repeated D N ≠ bits D.language N := by
  rw [lt_iff_le_and_ne,and_iff_right (QGCT.Prefix.cutoff_mono D
    (show N ≤ N+1 from Nat.le_succ N)),← repeated_cost D N,← true_cost D N]
  exact (cost_injective D N).ne_iff

def children (D : Description) (N : ℕ) := univ.image (cost D N)

theorem children_card (D : Description) (N : ℕ) :
    (children D N).card = 2^(2^(N+1)) := by
  rw [children,card_image_of_injective _ (cost_injective D N)]
  simp [Answer]

theorem child (D : Description) (N : ℕ) (A : Answer N) : cost D N A ∈ children D N :=
  mem_image_of_mem _ (mem_univ A)

theorem repeated_mem (D : Description) (N : ℕ) :
    QGCT.Prefix.cutoff D N ∈ children D N :=
  repeated_cost D N ▸ child D N (repeated D N)

theorem child_survives (h : j ∈ children D N) : Matches D N (j-1) := by
  obtain ⟨A,_,rfl⟩ := mem_image.mp h
  exact (first D N A).1

def tree (D : Description) : ℕ → Finset ℕ
  | 0 => {QGCT.Prefix.cutoff D 0}
  | N+1 => tree D N ∪ children D N

theorem includes (D : Description) (N : ℕ) : QGCT.Prefix.cutoff D N ∈ tree D N := by
  cases N with
  | zero => simp [tree]
  | succ N =>
    rw [tree,← true_cost D N]
    exact mem_union_right _ (child D N _)

/-- Once a program has occurred as a minimum anywhere in the older
family, it can still match the current true prefix only as incumbent. -/
theorem only_survivor (h : j ∈ tree D N) (hm : Matches D N (j-1)) :
    j = QGCT.Prefix.cutoff D N := by
  induction N with
  | zero => simpa only [tree,mem_singleton] using h
  | succ N ih =>
    rcases mem_union.mp h with ho|hn
    · have he := ih ho (QGCT.Prefix.restrict D (N+1) hm (Nat.le_succ N))
      have hp := QGCT.Prefix.cutoff_pos D N
      have hl := QGCT.Prefix.cutoff_mono D (show N ≤ N+1 from Nat.le_succ _)
      have hu := prefix_le hm
      omega
    obtain ⟨A,_,rfl⟩ := mem_image.mp hn
    have hh := ((first D N A).2).symm.trans ((next_iff D N _).mp hm).2
    rw [hh,true_cost]

theorem meet (D : Description) (N : ℕ) :
    tree D N ∩ children D N = {QGCT.Prefix.cutoff D N} := by
  ext j
  rw [mem_inter,mem_singleton]
  exact ⟨fun h => only_survivor h.1 (child_survives h.2),by
    rintro rfl
    exact ⟨includes D N,repeated_mem D N⟩⟩

theorem mem_tree (D : Description) (M j : ℕ) :
    j ∈ tree D M ↔ j = QGCT.Prefix.cutoff D 0 ∨ ∃ n < M, j ∈ children D n := by
  induction M with
  | zero => simp [tree]
  | succ M ih =>
    rw [tree,mem_union,ih]
    constructor
    · rintro ((h|⟨n,hn,h⟩)|h)
      · exact .inl h
      · exact .inr ⟨n,by omega,h⟩
      · exact .inr ⟨M,by omega,h⟩
    rintro (h|⟨n,hn,h⟩)
    · exact .inl (.inl h)
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hn) with h'|rfl
    · exact .inl (.inr ⟨n,h',h⟩)
    · exact .inr h

theorem tree_card (D : Description) (M : ℕ) :
    (tree D M).card = 1 + ∑ n ∈ range M, (2^(2^(n+1))-1) := by
  induction M with
  | zero => simp [tree]
  | succ M ih =>
    rw [tree,sum_range_succ]
    have h := card_union_add_card_inter (tree D M) (children D M)
    rw [meet,card_singleton,ih,children_card] at h
    have hp : 0 < 2^(2^(M+1)) := by positivity
    omega

abbrev Column (M : ℕ) := Unit ⊕ ((n : Fin M) × Answer n.val)

def level (D : Description) (M : ℕ) : Column M → ℕ
  | .inl _ => QGCT.Prefix.cutoff D 0
  | .inr ⟨n,A⟩ => cost D n.val A

def passes (D : Description) (C M : ℕ) : Column M → Prop
  | .inl _ => Fits D C 0
  | .inr ⟨n,A⟩ => ∃ i : Fin C, Pass D n.val A i.val

theorem affordable (D : Description) (C M : ℕ) (y : Column M) :
    passes D C M y ↔ level D M y ≤ C := by
  rcases y with _|⟨n,A⟩
  · exact (QGCT.Prefix.cutoff_le D C 0).symm
  change (∃ i : Fin C, Pass D n.val A i.val) ↔ cost D n.val A ≤ C
  constructor
  · rintro ⟨i,hi⟩
    exact (cost_le hi).trans i.isLt
  intro hc
  refine ⟨⟨_,?_⟩,first D n.val A⟩
  unfold cost at *
  omega

theorem range_level (D : Description) (M j : ℕ) :
    j ∈ tree D M ↔ ∃ y, level D M y = j := by
  rw [mem_tree]
  constructor
  · rintro (rfl|⟨n,hn,h⟩)
    · exact ⟨.inl (),rfl⟩
    obtain ⟨A,_,rfl⟩ := mem_image.mp h
    exact ⟨.inr ⟨⟨n,hn⟩,A⟩,rfl⟩
  rintro ⟨_|⟨n,A⟩,rfl⟩
  · exact .inl rfl
  · exact .inr ⟨n.val,n.isLt,child D n.val A⟩

def branchGrid (D : Description) (C M : ℕ) (K : Type*) [Field K] :
    Matrix (Fin (C+1)) (Column M) K :=
  .of fun i j => if passes D i.val M j then 1 else 0

def clipped (D : Description) (C M : ℕ) := (tree D M).filter (· ≤ C)

theorem branch_rank (D : Description) (C M : ℕ) (K : Type*) [Field K] :
    (branchGrid D C M K).rank = (clipped D C M).card := by
  apply Event.comparison_rank C (level D M)
  · intro a
    simp only [clipped,mem_filter,range_level,and_comm]
  · intro i j
    simp only [branchGrid,of_apply,affordable]

/-- The total saturated rank has *no dependence* on the verifier. -/
theorem saturated (D : Description) (C M : ℕ) (K : Type*) [Field K]
    (h : (tree D M).sup id ≤ C) :
    (branchGrid D C M K).rank = 1 + ∑ n ∈ range M, (2^(2^(n+1))-1) := by
  have hc : clipped D C M = tree D M :=
    filter_true_of_mem (fun _ ht => (le_sup (f := id) ht).trans h)
  rw [branch_rank,hc,tree_card]

def options (D : Description) (C N : ℕ) :=
  ((univ : Finset (Fin C)).filter (fun i => Matches D N i.val)).image fun i =>
    bits (QGCT.Uniform.Search.base i.val) N

theorem mem_options (D : Description) (C N : ℕ) (A : Answer N) :
    A ∈ options D C N ↔ cost D N A ≤ C := by
  rw [options,mem_image]
  constructor
  · rintro ⟨i,hi,h⟩
    exact (cost_le (show Pass D N A i.val from ⟨(mem_filter.mp hi).2,h⟩)).trans i.isLt
  intro ht
  have hh : cost D N A - 1 < C := by unfold cost at *; omega
  exact ⟨⟨_,hh⟩,mem_filter.mpr ⟨mem_univ _,(first D N A).1⟩,(first D N A).2⟩

theorem active_count (D : Description) (C N : ℕ) :
    ((children D N).filter (· ≤ C)).card = (options D C N).card := by
  have h : (children D N).filter (· ≤ C) = (options D C N).image (cost D N) := by
    ext j
    simp only [children,mem_filter,mem_image,mem_univ,true_and,mem_options]
    exact ⟨fun ⟨⟨A,he⟩,hj⟩ => ⟨A,he.symm ▸ hj,he⟩,
      fun ⟨A,hA,he⟩ => ⟨⟨A,he⟩,he ▸ hA⟩⟩
  rw [h,card_image_of_injective _ (cost_injective D N)]

theorem options_pos (D : Description) (C N : ℕ) :
    0 < (options D C N).card ↔ QGCT.Prefix.cutoff D N ≤ C := by
  rw [card_pos]
  exact ⟨fun ⟨A,hA⟩ => (extends_prefix D N A).trans ((mem_options ..).mp hA),
    fun hc => ⟨_,(mem_options ..).mpr ((repeated_cost D N).trans_le hc)⟩⟩

/-- At any finite budget the rank increment is the number of distinct
next answers among all surviving programs, less one, truncated at zero. -/
theorem growth (D : Description) (C N : ℕ) (K : Type*) [Field K] :
    (branchGrid D C (N+1) K).rank =
      (branchGrid D C N K).rank + ((options D C N).card - 1) := by
  have h := card_union_add_card_inter (clipped D C N) ((children D N).filter (· ≤ C))
  have hi : clipped D C N ∩ ((children D N).filter (· ≤ C)) =
      ({QGCT.Prefix.cutoff D N} : Finset ℕ).filter (· ≤ C) := by
    rw [← meet D N,clipped]
    ext j
    simp only [mem_inter,mem_filter]
    tauto
  rw [hi,active_count,clipped,← Finset.filter_union] at h
  rw [branch_rank,branch_rank,clipped,tree,clipped]
  by_cases hc : QGCT.Prefix.cutoff D N ≤ C
  · have hp := (options_pos D C N).mpr hc
    rw [filter_singleton,ite_eq_left hc,card_singleton] at h
    omega
  · have hp := mt (options_pos D C N).mp hc
    rw [filter_singleton,ite_eq_right hc,card_empty] at h
    omega

/-- A single length separates all distinct languages in a finite initial
family, independently of the verifier that is being compared. -/
theorem stop (B : ℕ) : ∃ L : ℕ, ∀ (D : Description) (C N : ℕ),
    C ≤ B → L ≤ N → (options D C N).card ≤ 1 := by
  have h (i j : Fin B) : ∃ l : ℕ, (∀ x : Word, x.length ≤ l →
      (x ∈ QGCT.Uniform.Search.base i.val ↔ x ∈ QGCT.Uniform.Search.base j.val)) →
      QGCT.Uniform.Search.base i.val = QGCT.Uniform.Search.base j.val := by
    by_cases he : QGCT.Uniform.Search.base i.val = QGCT.Uniform.Search.base j.val
    · exact ⟨0,fun _ => he⟩
    obtain ⟨x,hx⟩ := not_forall.mp (mt Set.ext he)
    exact ⟨x.length,fun hg => False.elim (hx (hg x le_rfl))⟩
  choose t ht using h
  refine ⟨univ.sup (fun i => univ.sup (t i)),?_⟩
  intro D C N hc hn
  refine card_le_one.mpr ?_
  intro A ha A' ha'
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ha'
  have hei : Matches D N i.val := (mem_filter.mp hi).2
  have hej : Matches D N j.val := (mem_filter.mp hj).2
  let i' : Fin B := ⟨_,i.isLt.trans_le hc⟩
  let j' : Fin B := ⟨_,j.isLt.trans_le hc⟩
  have hl : t i' j' ≤ N := (le_sup (f := t i') (mem_univ j')).trans
    ((le_sup (f := fun a => univ.sup (t a)) (mem_univ i')).trans hn)
  have he : QGCT.Uniform.Search.base i.val = QGCT.Uniform.Search.base j.val :=
    ht i' j' (fun x hx => (hei x (hx.trans hl)).trans (hej x (hx.trans hl)).symm)
  rw [he]

theorem options_same (h : ∀ x : Word, x.length ≤ N →
    (x ∈ D.language ↔ x ∈ E.language)) (C : ℕ) :
    options D C N = options E C N := by
  unfold options
  congr 1
  ext i
  simp only [mem_filter,mem_univ,true_and]
  exact ⟨fun g x hx => (g x hx).trans (h x hx),
    fun g x hx => (g x hx).trans (h x hx).symm⟩

/-- All rank measurements with budgets through B and *unbounded* length
horizons depend only on a fixed finite prefix. -/
theorem finite_prefix (B : ℕ) : ∃ L : ℕ, ∀ (D E : Description),
    QGCT.Prefix.cutoff D 0 = QGCT.Prefix.cutoff E 0 →
    (∀ x : Word, x.length ≤ L → (x ∈ D.language ↔ x ∈ E.language)) →
    ∀ C ≤ B, ∀ M (K : Type*) [Field K],
      (branchGrid D C M K).rank = (branchGrid E C M K).rank := by
  obtain ⟨L,hL⟩ := stop B
  refine ⟨L,?_⟩
  intro D E h0 h C hc M K _
  induction M with
  | zero => rw [branch_rank,branch_rank,clipped,clipped,tree,tree,h0]
  | succ M ih =>
    rw [growth,growth,ih]
    rcases le_total M L with hm|hm
    · rw [options_same (fun x hx => h x (hx.trans hm)) C]
    · have hD := hL D C M hc hm
      have hE := hL E C M hc hm
      omega

/-- One easy verifier preserves every finite-budget branching rank, at
all horizon lengths, together with the exact paired data and the
weighted error guarantee from the semantic replay construction. -/
theorem finite_replay (N B : ℕ) {w : ℕ → ℝ} (hw : Integrable w) {ε : ℝ} (hε : 0 < ε) :
    ∃ (D : Description) (i : ℕ), Evidence N B w ε D i ∧
      ∀ C ≤ B, ∀ M (K : Type*) [Field K],
        (branchGrid D C M K).rank = (branchGrid sat C M K).rank := by
  obtain ⟨L,hL⟩ := finite_prefix B
  obtain ⟨D,i,h⟩ := replay (max L N) B hw hε
  have hk := h.keeps
  refine ⟨D,i,⟨h.outside,h.single,h.bounded,
    fun m hm => h.prefix_eq m (hm.trans (le_max_right ..)),h.price_le,
    ⟨hk.length,hk.promise,hk.single,fun x hx => hk.first x (hx.trans (le_max_right ..)),
      hk.pairs,hk.orbit⟩,h.includes,h.correct,h.finite_loss,h.total,h.canonical,h.tests⟩,
      hL D sat (h.prefix_eq 0 (Nat.zero_le _)) ?_⟩
  intro x hx
  rw [D.accepts,sat.accepts,hk.length,sat_length]
  simp only [hk.first x (hx.trans (le_max_left ..))]

/-- Every clocked language has a representative in one finite family
on all inputs through a fixed length. This bound does not depend on D. -/
theorem finite_pool (M : ℕ) : ∃ B : ℕ, ∀ i : ℕ, ∃ j < B, ∀ x : Word, x.length ≤ M →
    (x ∈ QGCT.Uniform.Search.base j ↔ x ∈ QGCT.Uniform.Search.base i) := by
  have hs := Set.finite_range (QGCT.Prefix.word M)
  have hh (s : Finset Word) : ∃ j, QGCT.Uniform.Search.base j = (s : Set Word) :=
    QGCT.Uniform.Search.exhaustive s.finite_toSet.mem_P
  choose u hu using hh
  refine ⟨hs.toFinset.powerset.sup u + 1,?_⟩
  intro i
  let s := hs.toFinset.filter fun x => x ∈ QGCT.Uniform.Search.base i
  refine ⟨u s,Nat.lt_succ_of_le (le_sup (f := u) (mem_powerset.mpr (filter_subset _ _))),?_⟩
  intro x hx
  rw [hu,mem_coe]
  unfold s
  rw [mem_filter]
  exact and_iff_right (hs.mem_toFinset.mpr (QGCT.Prefix.includes M x hx))

/-- One finite budget saturates each complete branching experiment of
a given depth for *all* descriptions at once. -/
theorem full (M : ℕ) : ∃ B : ℕ, ∀ D : Description, (tree D M).sup id ≤ B := by
  obtain ⟨B,hB⟩ := finite_pool M
  refine ⟨B,fun D => Finset.sup_le ?_⟩
  intro y hy
  change y ≤ B
  rcases (mem_tree ..).mp hy with rfl|⟨n,hn,hy⟩
  · obtain ⟨j,hj,he⟩ := hB (QGCT.Prefix.cutoff D 0-1)
    exact (prefix_le (show Matches D 0 j from fun x hx =>
      (he x (hx.trans (Nat.zero_le _))).trans (incumbent D 0 x hx))).trans hj
  obtain ⟨A,_,rfl⟩ := mem_image.mp hy
  obtain ⟨j,hj,he⟩ := hB (cost D n A-1)
  refine (cost_le (show Pass D n A j from ⟨?_,?_⟩)).trans hj
  · intro x hx
    exact (he x (hx.trans hn.le)).trans ((first D n A).1 x hx)
  · refine Eq.trans ?_ (first D n A).2
    funext v
    apply Bool.eq_iff_iff.mpr
    simp only [bits,decide_eq_true_eq]
    exact he _ (List.length_ofFn.le.trans hn)

theorem universal (M : ℕ) : ∃ B : ℕ, ∀ C ≥ B, ∀ (D : Description) (K : Type*) [Field K],
    (branchGrid D C M K).rank = 1 + ∑ n ∈ range M, (2^(2^(n+1))-1) := by
  obtain ⟨B,hB⟩ := full M
  exact ⟨B,fun C hc D K _ => saturated D C M K ((hB D).trans hc)⟩

/-- The branching experiment has unbounded rank even for every easy
target, with a common budget threshold and a common horizon threshold. -/
theorem uniform_growth (R : ℕ) : ∃ B : ℕ, ∀ C ≥ B, ∀ M > R,
    ∀ (D : Description) (K : Type*) [Field K], R < (branchGrid D C M K).rank := by
  obtain ⟨B,hB⟩ := full (R+1)
  refine ⟨B,?_⟩
  intro C hc M hm D K _
  rw [branch_rank]
  have hs : children D R ⊆ clipped D C M := by
    intro j hj
    have ht : j ∈ tree D (R+1) := (mem_tree ..).mpr (.inr ⟨R,by omega,hj⟩)
    exact mem_filter.mpr ⟨(mem_tree ..).mpr (.inr ⟨R,hm,hj⟩),
      (le_sup (f := id) ht).trans ((hB D).trans hc)⟩
  apply lt_of_lt_of_le _ (card_le_card hs)
  rw [children_card]
  exact (Nat.lt_succ_self R).trans (Nat.lt_two_pow_self.trans Nat.lt_two_pow_self)

/-! ## The budget of first growth is a complete prefix invariant. -/

theorem different (D : Description) (N : ℕ) :
    ∃ c : ℕ, ∃ A : Answer N, A ≠ repeated D N ∧ cost D N A = c := by
  let A : Answer N := fun v => !repeated D N v
  refine ⟨_,A,?_,rfl⟩
  intro he
  have h := congrFun he (fun _ => false)
  exact Bool.not_ne_self _ h

/-- The least budget at which two different next answers occur.
It is read off the ranks at horizons N and N+1. -/
def fork (D : Description) (N : ℕ) := Nat.find (different D N)

theorem fork_spec (D : Description) (N : ℕ) :
    ∃ A : Answer N, A ≠ repeated D N ∧ cost D N A = fork D N :=
  Nat.find_spec (different D N)

theorem fork_le_cost (ha : A ≠ repeated D N) : fork D N ≤ cost D N A :=
  Nat.find_min' (different D N) ⟨A,ha,rfl⟩

theorem old_lt (D : Description) (N : ℕ) : QGCT.Prefix.cutoff D N < fork D N := by
  obtain ⟨A,ha,hc⟩ := fork_spec D N
  rw [← hc]
  refine lt_of_le_of_ne (extends_prefix D N A) ?_
  intro h
  exact ha (cost_injective D N (h.symm.trans (repeated_cost D N).symm))

theorem fork_le (D : Description) (N C : ℕ) :
    fork D N ≤ C ↔ 1 < (options D C N).card := by
  rw [one_lt_card]
  constructor
  · intro h
    obtain ⟨A,ha,hc⟩ := fork_spec D N
    exact ⟨A,(mem_options ..).mpr (hc.trans_le h),repeated D N,
      (mem_options ..).mpr ((repeated_cost D N).trans_le ((old_lt D N).le.trans h)),ha⟩
  rintro ⟨A,hA,B,hB,h⟩
  by_cases ha : A = repeated D N
  · exact (fork_le_cost (show B ≠ repeated D N from fun hb => h (ha.trans hb.symm))).trans
      ((mem_options ..).mp hB)
  exact (fork_le_cost ha).trans ((mem_options ..).mp hA)

theorem fork_rank (D : Description) (N C : ℕ) (K : Type*) [Field K] :
    fork D N ≤ C ↔ (branchGrid D C N K).rank < (branchGrid D C (N+1) K).rank := by
  rw [fork_le,growth]
  omega

theorem fork_matches (D : Description) (N : ℕ) : Matches D N (fork D N-1) := by
  obtain ⟨A,_,ha⟩ := fork_spec D N
  rw [← ha]
  exact (first D N A).1

/-- Equality of *one number* read from the rank increments is equivalent
to equality on the entire prefix, even for different descriptions. -/
theorem fork_eq_iff (D E : Description) (N : ℕ) :
    fork D N = fork E N ↔
    ∀ x : Word, x.length ≤ N → (x ∈ D.language ↔ x ∈ E.language) := by
  constructor
  · intro he x hx
    have hd := fork_matches D N x hx
    rw [he] at hd
    exact hd.symm.trans (fork_matches E N x hx)
  intro h
  have he (C : ℕ) : fork D N ≤ C ↔ fork E N ≤ C := by
    rw [fork_le,fork_le,options_same h]
  exact le_antisymm ((he _).mpr le_rfl) ((he _).mp le_rfl)

/-- A comparison step jumps at least to the first branching budget. -/
theorem crossing (D : Description) (N : ℕ) :
    QGCT.Prefix.cutoff D N < QGCT.Prefix.cutoff D (N+1) ↔
    fork D N ≤ QGCT.Prefix.cutoff D (N+1) := by
  refine ⟨fun h => ?_,fun h => (old_lt D N).trans_le h⟩
  rw [← true_cost D N]
  exact fork_le_cost ((strict_iff D N).mp h).symm

theorem exact_crossing (D : Description) (N : ℕ) (K : Type*) [Field K] :
    QGCT.Prefix.cutoff D N < QGCT.Prefix.cutoff D (N+1) ↔
    (branchGrid D (QGCT.Prefix.cutoff D (N+1)) N K).rank <
    (branchGrid D (QGCT.Prefix.cutoff D (N+1)) (N+1) K).rank := by
  rw [crossing,fork_rank D _ _ K]

theorem survives_iff (D : Description) (N : ℕ) :
    Matches D (N+1) (fork D N-1) ↔ fork D N = QGCT.Prefix.cutoff D (N+1) := by
  constructor
  · intro h
    obtain ⟨A,_,ha⟩ := fork_spec D N
    rw [← ha] at h ⊢
    have ht := (first D N A).2.symm.trans ((next_iff D N _).mp h).2
    rw [ht,true_cost]
  intro h
  rw [h]
  exact incumbent _ _

/-- A genuine step makes its growth budget smaller than *every*
later growth budget. -/
theorem tail_minimum (h : QGCT.Prefix.cutoff D N < QGCT.Prefix.cutoff D (N+1))
    (hm : N < M) : fork D N < fork D M :=
  ((crossing D N).mp h).trans_lt
    ((QGCT.Prefix.cutoff_mono D hm).trans_lt (old_lt D M))

theorem fork_ne (D : Description) (h : N < M) : fork D N ≠ fork D M := by
  intro he
  have hm := fork_matches D M
  rw [← he] at hm
  have hh := (survives_iff D N).mp (QGCT.Prefix.restrict D M hm h)
  have hs := (old_lt D N).trans_eq hh
  exact (tail_minimum hs h).ne he

theorem fork_injective (D : Description) : Function.Injective (fork D) := by
  intro N M he
  exact (lt_trichotomy N M).resolve_left (fun h => fork_ne D h he) |>.resolve_right
    (fun h => fork_ne D h he.symm)

/-- Even the successive minima among *all future* growth budgets occur
cofinally for every target. These potential steps alone cannot witness
divergence of the original comparison table. -/
theorem cofinal_minima (D : Description) (B : ℕ) :
    ∃ N ≥ B, ∀ M > N, fork D N < fork D M := by
  have h : ∃ u : ℕ, ∃ N ≥ B, fork D N = u := ⟨_,B,le_rfl,rfl⟩
  obtain ⟨N,hN,he⟩ := Nat.find_spec h
  refine ⟨N,hN,?_⟩
  intro M hm
  refine lt_of_le_of_ne ?_ (fork_ne D hm)
  rw [he]
  exact Nat.find_min' h ⟨M,hN.trans hm.le,rfl⟩

/-- A test using only two adjacent first-growth budgets and the fixed
clocked catalogue. The test itself does not mention the target. -/
def Linked (N u v : ℕ) : Prop :=
  ∃ j : ℕ, j+1 < u ∧ ∀ x : Word, x.length ≤ N+1 →
    (x ∈ QGCT.Uniform.Search.base j ↔ x ∈ QGCT.Uniform.Search.base (v-1))

theorem linked_iff (D : Description) (N : ℕ) :
    Linked N (fork D N) (fork D (N+1)) ↔
      QGCT.Prefix.cutoff D N = QGCT.Prefix.cutoff D (N+1) := by
  have hm := fork_matches D (N+1)
  constructor
  · rintro ⟨j,hj,h⟩
    have hh : Matches D (N+1) j := fun x hx => (h x hx).trans (hm x hx)
    refine le_antisymm (QGCT.Prefix.cutoff_mono D (Nat.le_succ N)) ?_
    exact le_of_not_gt (fun ht => hj.not_ge
      (((crossing D N).mp ht).trans (prefix_le hh)))
  intro he
  have hp := QGCT.Prefix.cutoff_pos D N
  have ht := old_lt D N
  refine ⟨QGCT.Prefix.cutoff D (N+1)-1,by omega,?_⟩
  exact fun x hx => (incumbent D (N+1) x hx).trans (hm x hx).symm

def Covered (N C u : ℕ) := ∃ j < C, ∀ x : Word, x.length ≤ N →
    (x ∈ QGCT.Uniform.Search.base j ↔ x ∈ QGCT.Uniform.Search.base (u-1))

theorem covered_iff (D : Description) (N C : ℕ) :
    Covered N C (fork D N) ↔ QGCT.Prefix.cutoff D N ≤ C := by
  rw [QGCT.Prefix.cutoff_le]
  constructor
  · rintro ⟨j,hj,h⟩
    exact ⟨⟨j,hj⟩,fun x hx => (h x hx).trans (fork_matches D N x hx)⟩
  rintro ⟨j,h⟩
  exact ⟨j.val,j.isLt,fun x hx => (h x hx).trans (fork_matches D N x hx).symm⟩

/-- A step contributes one rank exactly when the adjacent budgets
fail to link and the new prefix is covered. -/
theorem step_charge (D : Description) (N C : ℕ) (K : Type*) [Field K] :
    (grid D C (N+1) K).rank = (grid D C N K).rank +
      if Covered (N+1) C (fork D (N+1)) ∧ ¬ Linked N (fork D N) (fork D (N+1))
      then 1 else 0 := by
  rw [grid_rank,grid_rank,covered_iff,linked_iff]
  have hmono := QGCT.Prefix.cutoff_mono D (show N ≤ N+1 from Nat.le_succ N)
  by_cases hc : QGCT.Prefix.cutoff D (N+1) ≤ C
  · have he : seen D C (N+1) =
        Insert.insert (QGCT.Prefix.cutoff D (N+1)) (seen D C N) := by
      rw [seen,seen,range_add_one,image_insert,filter_insert,ite_eq_left hc]
    rw [he]
    by_cases hs : QGCT.Prefix.cutoff D N = QGCT.Prefix.cutoff D (N+1)
    · have hi : QGCT.Prefix.cutoff D (N+1) ∈ seen D C N :=
        (QGCT.Prefix.mem_seen ..).mpr ⟨⟨N,le_rfl,hs⟩,hc⟩
      rw [insert_eq_of_mem hi,ite_eq_right (fun h => h.2 hs),add_zero]
    have hn : QGCT.Prefix.cutoff D (N+1) ∉ seen D C N := by
      intro h
      obtain ⟨j,hj,he⟩ := ((QGCT.Prefix.mem_seen ..).mp h).1
      exact hs (le_antisymm hmono (he ▸ QGCT.Prefix.cutoff_mono D hj))
    rw [card_insert_of_notMem hn,ite_eq_left ⟨hc,hs⟩]
  rw [ite_eq_right (fun h => hc h.1),add_zero,seen,seen,range_add_one,image_insert,
    filter_insert,ite_eq_right hc]

/-- The rank of every original rectangle is recovered from the
first-growth budgets alone, using the fixed catalogue for comparisons. -/
theorem read_rank (D : Description) (M C : ℕ) (K : Type*) [Field K] :
    (grid D C M K).rank =
      (if Covered 0 C (fork D 0) then 1 else 0) +
      ∑ N ∈ range M, (if Covered (N+1) C (fork D (N+1)) ∧
        ¬ Linked N (fork D N) (fork D (N+1)) then 1 else 0) := by
  induction M with
  | zero =>
    rw [grid_rank,covered_iff,seen]
    by_cases hc : QGCT.Prefix.cutoff D 0 ≤ C <;> simp [filter_singleton,hc]
  | succ M ih => rw [step_charge,ih,sum_range_succ,add_assoc]

theorem breaks_iff (D : Description) :
    D.language ∉ Cslib.Complexity.P encBits ↔
      ∀ B : ℕ, ∃ N ≥ B, ¬ Linked N (fork D N) (fork D (N+1)) := by
  rw [← QGCT.Prefix.cutoff_bounded]
  constructor
  · intro h B
    by_contra! hm
    apply h
    refine ⟨QGCT.Prefix.cutoff D B,?_⟩
    rintro _ ⟨n,rfl⟩
    rcases le_total n B with hn|hn
    · exact QGCT.Prefix.cutoff_mono D hn
    induction n,hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact ((linked_iff D n).mp (hm n hn)).symm.le.trans ih
  rintro h ⟨b,hb⟩
  have he (k : ℕ) : ∃ N, k ≤ QGCT.Prefix.cutoff D N := by
    induction k with
    | zero => exact ⟨0,Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨N,hN⟩ := ih
      obtain ⟨M,hm,hn⟩ := h N
      have ht : QGCT.Prefix.cutoff D M < QGCT.Prefix.cutoff D (M+1) :=
        lt_of_le_of_ne (QGCT.Prefix.cutoff_mono D (Nat.le_succ M))
          (mt (linked_iff D M).mpr hn)
      exact ⟨M+1,(hN.trans (QGCT.Prefix.cutoff_mono D hm)).trans_lt ht⟩
  obtain ⟨N,hN⟩ := he (b+1)
  exact Nat.not_succ_le_self _ (hN.trans (hb (Set.mem_range_self N)))

theorem sat_breaks : YonedaAI.UniformGoal ↔
    ∀ B : ℕ, ∃ N ≥ B, ¬ Linked N (fork sat N) (fork sat (N+1)) := by
  rw [uniform_sat,breaks_iff]

end AllAnswers

end Replay


end Layout

end Cut

end Suffix

end CloudGeometry

end QGCT.Cycles
