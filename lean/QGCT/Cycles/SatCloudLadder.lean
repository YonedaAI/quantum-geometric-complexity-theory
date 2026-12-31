module

public import QGCT.Cycles.SatCloudDetection

/-!
# Arbitrary finite comparison ranks in a single easy replay

Add finitely many decoded core lengths to the protected set. One fresh
length gives two continuations with the same old table and different
next costs. Iteration builds a *single* bounded-table description with
arbitrarily many distinct thresholds missing from the entire SAT table.
The witnesses for different prescribed ranks may be different programs.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Finset Filter Matrix
open scoped Classical

namespace QGCT.Cycles.CloudGeometry.Suffix.Cut.Layout.Replay
namespace Ladder

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing.MultiTapeTM QGCT.Prefix
open QGCT.Deletion (Word formula Thin density_nonneg)
open QGCT.Consistency QGCT.Consistency.Duplicate
open QGCT.Cycles.Switching QGCT.Cycles.PrefixGeometry.Orientation
open Cslib.Complexity.UniformDiagonalization
open QGCT.Catalog.Split (Name)
open AllAnswers Detection

variable {N L B C M K n k m p q a i : ℕ} {x y z : Word} {S T : Finset ℕ}
variable {D E : Description}

def extra (S : Finset ℕ) (x : Word) := decide ((canonicalCore x).length ∈ S)

def pinned (N : ℕ) (S : Finset ℕ) (x : Word) := protectedRow N x || extra S x

theorem extra_poly (S : Finset ℕ) : Legal (extra S) := by
  obtain ⟨g,hg,he⟩ := S.finite_toSet.mem_P (enc := encUnary)
  have h : extra S = fun x => g (canonicalCore x).length := by
    funext x
    apply Bool.eq_iff_iff.mpr
    rw [extra,decide_eq_true_eq,← he]
    rfl
  rw [h]
  exact hg.comp (ComputableInPolyTime.length_bits.comp core_poly)

theorem pinned_poly (N : ℕ) (S : Finset ℕ) : Legal (pinned N S) :=
  (protected_poly N).bool_or' (extra_poly S)

theorem extension (N : ℕ) (S : Finset ℕ) :
    ∃ V ∈ Cslib.Complexity.P encBits, Extends sat (pinned N S) V := by
  let E := {x : Word | x.length ≤ S.sup id ∧ x ∈ sat.language}
  have hs : E.Finite := (Set.finite_range (QGCT.Prefix.word (S.sup id))).subset
    fun x hx => QGCT.Prefix.includes _ _ hx.1
  obtain ⟨g,hg,hg'⟩ := hs.mem_P (enc := encBits)
  obtain ⟨V,⟨f,hf,hf'⟩,hv⟩ := extends_protected N
  let t := fun x => if extra S x then g (canonicalCore x) else f x
  have ht : Legal t := (extra_poly S).ite' (hg.comp core_poly) hf
  refine ⟨{x | t x},⟨t,ht,fun _ => Iff.rfl⟩,?_⟩
  intro x hx
  change t x = true ↔ _
  by_cases he : extra S x = true
  · rw [show t x = g (canonicalCore x) from ite_eq_left he,← hg']
    rw [extra,decide_eq_true_eq] at he
    have hh : (canonicalCore x).length ≤ S.sup id := le_sup (f := id) he
    exact (and_iff_right hh).trans (core_sat x)
  rw [show t x = f x from ite_eq_right he,← hf']
  exact hv x ((Bool.or_eq_true _ _ |>.mp hx).resolve_right he)

def program (N : ℕ) (S : Finset ℕ) := preserve (pinned_poly N S) (max 100 N)

theorem program_poly (N : ℕ) (S : Finset ℕ) :
    (program N S).language ∈ Cslib.Complexity.P encBits :=
  (preserve_poly ..).mpr (extension N S)

theorem cover_pinned (N : ℕ) (S : Finset ℕ) (x : Word) :
    cover (pinned N S) (max 100 N) x = true ↔ pinned N S x = true := by
  rw [cover_iff]
  refine ⟨?_,Or.inl⟩
  rintro (h|h)
  · exact h
  have hh := (protected_iff N x).mp ((cover_iff ..).mpr (Or.inr h))
  simp [pinned,hh]

theorem program_iff (N : ℕ) (S : Finset ℕ) (x : Word) :
    x ∈ (program N S).language ↔
    x ∈ (witness N).language ∧ ((canonicalCore x).length ∈ S → x ∈ sat.language) := by
  rw [program,preserve,adjusted_mem sat_length,cover_pinned,witness_iff]
  simp only [pinned,Bool.or_eq_true,extra,decide_eq_true_eq]
  tauto

theorem same_core (N : ℕ) (S : Finset ℕ)
    (h : (reduce (formula x)).Perm (reduce (formula y))) :
    x ∈ (program N S).language ↔ y ∈ (program N S).language := by
  have he : (canonicalCore x).length = (canonicalCore y).length := length_enc_perm h
  have hsat : x ∈ sat.language ↔ y ∈ sat.language := by
    rw [QGCT.Deletion.semantics,QGCT.Deletion.semantics]
    apply exists_congr
    intro τ
    rw [← reduced_eval _ τ,← reduced_eval (formula y) τ]
    simp only [CNF.eval_eq_true_iff,h.mem_iff]
  rw [program_iff,program_iff,witness_permutation N h,he,hsat]

theorem core_invariant (N : ℕ) (S : Finset ℕ) : CoreInvariant (program N S).language :=
  fun _ _ h => same_core N S (List.Perm.of_eq h)

theorem leaves (N : ℕ) (S : Finset ℕ) : Leaves (program N S).language := by
  intro x hx
  have ht : x ∈ (witness N).language ↔ x ∈ sat.language := witness_leaves N x hx
  change x ∈ (program N S).language ↔ x ∈ sat.language
  rw [program_iff,ht]
  tauto

/-- Agreement through the indicated input length. -/
def Same (D E : Description) (m : ℕ) :=
  ∀ x : Word, x.length ≤ m → (x ∈ D.language ↔ x ∈ E.language)

theorem Same.trans {G : Description} (h : Same D E m) (hh : Same E G n) (hm : m ≤ n) :
    Same D G m := fun x hx => (h x hx).trans (hh x (hx.trans hm))

theorem Same.cost (h : Same D E m) (hn : n ≤ m) :
    QGCT.Prefix.cutoff D n = QGCT.Prefix.cutoff E n := by
  apply le_antisymm
  · obtain ⟨i,hi⟩ := at_cutoff E n
    exact (QGCT.Prefix.cutoff_le D _ _).mpr
      ⟨i,fun x hx => (hi x hx).trans (h x (hx.trans hn)).symm⟩
  obtain ⟨i,hi⟩ := at_cutoff D n
  exact (QGCT.Prefix.cutoff_le E _ _).mpr
    ⟨i,fun x hx => (hi x hx).trans (h x (hx.trans hn))⟩

theorem same_of_cost (he : QGCT.Prefix.cutoff D n = QGCT.Prefix.cutoff E n) :
    Same D E n := by
  have h := incumbent D n
  rw [he] at h
  exact fun x hx => (h x hx).symm.trans (incumbent E n x hx)

theorem single_extension (N m : ℕ) (S : Finset ℕ) {a : ℕ} (h : cap m < a) :
    Same (program N S) (program N (Insert.insert a S)) m := by
  intro x hx
  have hn : (canonicalCore x).length ≠ a :=
    ((cap_covers (hx.trans (le_max_right 100 m))).trans_lt h).ne
  rw [program_iff,program_iff]
  simp [hn]

/-- Four clauses suffice even after every prior protection is imposed.
The candidate accepts the new negative and a one-length extension rejects
it. All of the old prefix can be held fixed. -/
theorem alternatives (N m : ℕ) (S : Finset ℕ) :
    ∃ (x : Word) (T : Finset ℕ), m < x.length ∧ Duplicate.clauses x = 4 ∧
      Same (program N S) (program N T) m ∧ x ∈ (program N S).language ∧
      x ∉ (program N T).language ∧ x ∉ sat.language := by
  let d := max (cap m) (max (cap N) (S.sup id)) + 1
  let i : Name d := ⟨0,Nat.two_pow_pos _⟩
  let x := encCNF (forbidden 0 i)
  let a := (canonicalCore x).length
  have he : 8*d+19 ≤ a := core_length 0 i
  have hl : cap m < a := by unfold d at *; omega
  have hu : S.sup id < a := by unfold d at *; omega
  have hn : (canonicalCore x).length ∉ S := fun h =>
    hu.not_ge (le_sup (f := id) h)
  obtain ⟨hy,hz⟩ := witness_wrong (show cap N ≤ d by unfold d; omega) 0 i
  refine ⟨x,Insert.insert a S,?_,?_,single_extension N m S hl,
    (program_iff ..).mpr ⟨hy,fun h => False.elim (hn h)⟩,?_,hz⟩
  · exact lt_of_not_ge fun h => hl.not_ge (cap_covers (h.trans (le_max_right 100 m)))
  · unfold x
    rw [Duplicate.clauses,QGCT.Consistency.decode,forbidden,
      List.length_append,List.length_append]
    rfl
  · intro h
    exact hz (((program_iff ..).mp h).2 (mem_insert_self ..))

theorem advance (N m : ℕ) (S : Finset ℕ) :
    ∃ (T : Finset ℕ) (n : ℕ), m < n ∧ Same (program N S) (program N T) m ∧
      QGCT.Prefix.cutoff (program N S) m < QGCT.Prefix.cutoff (program N T) n := by
  obtain ⟨x,T,hx,_,hs,hy,hz,_⟩ := alternatives N m S
  have hm := QGCT.Prefix.cutoff_mono (program N S) hx.le
  rcases lt_or_eq_of_le hm with ht|ht
  · exact ⟨S,_,hx,fun _ _ => Iff.rfl,ht⟩
  refine ⟨T,_,hx,hs,lt_of_le_of_ne ((hs.cost le_rfl).le.trans
    (QGCT.Prefix.cutoff_mono _ hx.le)) ?_⟩
  intro he
  exact hz ((same_of_cost (ht.symm.trans he) x le_rfl).mp hy)

theorem climb (N m : ℕ) (S : Finset ℕ) (k : ℕ) :
    ∃ (T : Finset ℕ) (n : ℕ) (J : Finset ℕ), m ≤ n ∧ Same (program N S) (program N T) m ∧
      J.card = k ∧ ∀ a ∈ J, QGCT.Prefix.cutoff (program N S) m < a ∧
        ∃ j ≤ n, QGCT.Prefix.cutoff (program N T) j = a := by
  induction k with
  | zero => exact ⟨S,m,∅,le_rfl,fun _ _ => Iff.rfl,rfl,by simp⟩
  | succ k ih =>
    obtain ⟨T,n,J,hm,hs,hJ,ht⟩ := ih
    obtain ⟨U,p,hp,hu,ha⟩ := advance N n T
    let a := QGCT.Prefix.cutoff (program N U) p
    have hne : a ∉ J := by
      intro h
      obtain ⟨j,hj,he⟩ := (ht _ h).2
      exact ha.not_ge (he.symm.le.trans (QGCT.Prefix.cutoff_mono _ hj))
    refine ⟨U,p,Insert.insert a J,hm.trans hp.le,hs.trans hu hm,
      (card_insert_of_notMem hne).trans (by rw [hJ]),?_⟩
    intro b hb
    rcases mem_insert.mp hb with rfl|hb
    · exact ⟨(hs.cost le_rfl).le.trans_lt ((QGCT.Prefix.cutoff_mono _ hm).trans_lt ha),
        p,le_rfl,rfl⟩
    obtain ⟨h₁,j,hj,he⟩ := ht _ hb
    exact ⟨h₁,j,hj.trans hp.le,(hu.cost hj).symm.trans he⟩

/-- Common thresholds certify common prefixes, even if the two
descriptions attain them at different horizons. -/
theorem overlap (he : QGCT.Prefix.cutoff D n = QGCT.Prefix.cutoff E p)
    (h₁ : m ≤ n) (h₂ : m ≤ p) : Same D E m := by
  have hh := incumbent D n
  rw [he] at hh
  exact fun x hx => (hh x (hx.trans h₁)).symm.trans (incumbent E p x (hx.trans h₂))

theorem absent_after (hd : ¬ Same D E m)
    (h : QGCT.Prefix.cutoff D m < QGCT.Prefix.cutoff D n) :
    QGCT.Prefix.cutoff D n ∉ Set.range (QGCT.Prefix.cutoff E) := by
  rintro ⟨j,he⟩
  have hn : m < n := lt_of_not_ge fun hb => h.not_ge (QGCT.Prefix.cutoff_mono _ hb)
  rcases le_total m j with hj|hj
  · exact hd (overlap he.symm hn.le hj)
  have ht := (overlap he.symm (hj.trans hn.le) le_rfl).cost le_rfl
  exact h.not_ge ((ht.trans he).symm.le.trans (QGCT.Prefix.cutoff_mono D hj))

/-- A single bounded-table program can realize any prescribed finite
number of distinct costs that never appear in the entire SAT table. -/
theorem outside_sat (N k : ℕ) :
    ∃ (T J : Finset ℕ), J.card = k ∧ ∀ a ∈ J,
      a ∈ Set.range (QGCT.Prefix.cutoff (program N T)) ∧
      a ∉ Set.range (QGCT.Prefix.cutoff sat) := by
  obtain ⟨x,_,_,_,_,hx,_,hy⟩ := alternatives N 0 ∅
  obtain ⟨T,n,J,_,hs,hJ,ht⟩ := climb N x.length ∅ k
  have hd : ¬ Same (program N T) sat x.length :=
    fun h => hy ((h x le_rfl).mp ((hs x le_rfl).mp hx))
  refine ⟨T,J,hJ,?_⟩
  intro a ha
  obtain ⟨hw,j,_,rfl⟩ := ht _ ha
  exact ⟨⟨j,rfl⟩,absent_after hd ((hs.cost le_rfl).symm.le.trans_lt hw)⟩

/-! ## Simultaneous comparison columns for two descriptions -/

def combined (D E : Description) (C M : ℕ) (K : Type*) [Field K] :=
  Matrix.fromCols (grid D C M K) (grid E C M K)

def price (D E : Description) (M : ℕ) : Fin (M+1) ⊕ Fin (M+1) → ℕ
  | .inl j => QGCT.Prefix.cutoff D j.val
  | .inr j => QGCT.Prefix.cutoff E j.val

theorem combined_rank (D E : Description) (C M : ℕ) (K : Type*) [Field K] :
    (combined D E C M K).rank = (seen D C M ∪ seen E C M).card := by
  apply Event.comparison_rank C (price D E M)
  · intro a
    rw [mem_union,mem_seen,mem_seen]
    constructor
    · rintro (⟨⟨j,hj,rfl⟩,hc⟩|⟨⟨j,hj,rfl⟩,hc⟩)
      · exact ⟨hc,.inl ⟨j,Nat.lt_succ_of_le hj⟩,rfl⟩
      · exact ⟨hc,.inr ⟨j,Nat.lt_succ_of_le hj⟩,rfl⟩
    rintro ⟨hc,j,rfl⟩
    cases j with
    | inl j => exact .inl ⟨⟨j.val,Nat.le_of_lt_succ j.isLt,rfl⟩,hc⟩
    | inr j => exact .inr ⟨⟨j.val,Nat.le_of_lt_succ j.isLt,rfl⟩,hc⟩
  intro i j
  cases j with
  | inl j => exact QGCT.Prefix.entry D C M K i j
  | inr j => exact QGCT.Prefix.entry E C M K i j

theorem common_levels (D E : Description) (C M a : ℕ) :
    a ∈ seen D C M ∩ seen E C M ↔
    a ≤ C ∧ ∃ n ≤ M, Same D E n ∧ QGCT.Prefix.cutoff D n = a := by
  rw [mem_inter,mem_seen,mem_seen]
  constructor
  · rintro ⟨⟨⟨i,hi,rfl⟩,hc⟩,⟨j,hj,he⟩,_⟩
    rcases le_total i j with h|h
    · exact ⟨hc,i,hi,overlap he.symm le_rfl h,rfl⟩
    have hs := overlap he.symm h le_rfl
    exact ⟨hc,j,hj,hs,(hs.cost le_rfl).trans he⟩
  rintro ⟨hc,n,hn,hs,rfl⟩
  exact ⟨⟨⟨n,hn,rfl⟩,hc⟩,⟨⟨n,hn,(hs.cost le_rfl).symm⟩,hc⟩⟩

/-- Inclusion-exclusion is exact at every budget and horizon. The
intersection term is the rank through the last common prefix. -/
theorem branch_point (hs : Same D E m) (hn : ¬ Same D E (m+1))
    (hm : m ≤ M) (C : ℕ) (K : Type*) [Field K] :
    (combined D E C M K).rank + (grid D C m K).rank =
      (grid D C M K).rank + (grid E C M K).rank := by
  have he : seen D C M ∩ seen E C M = seen D C m := by
    ext a
    rw [common_levels,mem_seen]
    constructor
    · rintro ⟨hc,n,_,h,rfl⟩
      have hu : n ≤ m := le_of_not_gt (fun ht => hn (fun x hx => h x (hx.trans ht)))
      exact ⟨⟨n,hu,rfl⟩,hc⟩
    rintro ⟨⟨n,hne,rfl⟩,hc⟩
    exact ⟨hc,n,hne.trans hm,fun x hx => hs x (hx.trans hne),rfl⟩
  rw [combined_rank,grid_rank,grid_rank,grid_rank,← he]
  exact card_union_add_card_inter ..

def Gain (A D : Description) (k : ℕ) :=
  ∃ C₀ : ℕ, ∀ C ≥ C₀, ∀ M ≥ C₀, ∀ (K : Type) [Field K],
    (grid A C M K).rank + k ≤ (combined A D C M K).rank

theorem gain_of_absent {A : Description} {J : Finset ℕ} (hJ : J.card = k)
    (h : ∀ a ∈ J, a ∈ Set.range (QGCT.Prefix.cutoff D) ∧
      a ∉ Set.range (QGCT.Prefix.cutoff A)) : Gain A D k := by
  obtain ⟨c,hc⟩ := seen_all D J (fun _ ha => (h _ ha).1)
  refine ⟨c,?_⟩
  intro C hC M hM K _
  have hh : J ⊆ seen D C M := by
    intro a ha
    obtain ⟨⟨j,hj,he⟩,hu⟩ := (mem_seen D c c).mp (hc c le_rfl ha)
    exact (mem_seen ..).mpr ⟨⟨j,hj.trans hM,he⟩,hu.trans hC⟩
  have hd : Disjoint (seen A C M) J := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨j,_,he⟩ := ((mem_seen A C M).mp ha).1
    exact (h a hb).2 ⟨j,he⟩
  rw [combined_rank,grid_rank,← hJ,← card_union_of_disjoint hd]
  exact card_le_card (union_subset_union Subset.rfl hh)

abbrev Additional := Gain sat

theorem many_additional (N k : ℕ) : ∃ T, Additional (program N T) k := by
  obtain ⟨T,_,hJ,h⟩ := outside_sat N k
  exact ⟨T,gain_of_absent hJ h⟩

/-- Arbitrarily large *persistent* extra rank from one description is
equivalent to divergence of its own table and a different language. -/
theorem unbounded_gain (A D : Description) :
    (∀ k, Gain A D k) ↔ D.language ≠ A.language ∧ D.language ∉ Cslib.Complexity.P encBits := by
  constructor
  · intro h
    constructor
    · intro he
      obtain ⟨c,hc⟩ := h 1
      have hh := hc c le_rfl c le_rfl ℚ
      have hs : Same D A c := fun _ _ => by rw [he]
      have hu : seen D c c ⊆ seen A c c := by
        intro a ha
        obtain ⟨⟨j,hj,rfl⟩,hb⟩ := (mem_seen ..).mp ha
        exact (mem_seen ..).mpr ⟨⟨j,hj,(hs.cost hj).symm⟩,hb⟩
      rw [combined_rank,grid_rank,union_eq_left.mpr hu] at hh
      omega
    rw [← rank_limit D ℚ]
    apply tendsto_atTop.mpr
    intro k
    obtain ⟨c,hc⟩ := h k
    filter_upwards [eventually_ge_atTop c] with n hn
    have hh := hc n hn n hn ℚ
    rw [combined_rank,grid_rank] at hh
    rw [grid_rank]
    exact Nat.le_of_add_le_add_left (hh.trans (card_union_le ..))
  rintro ⟨he,hn⟩ k
  obtain ⟨x,hx⟩ := not_forall.mp (mt Set.ext (show (D.language : Set Word) ≠ A.language from he))
  have hd : ¬ Same D A x.length := fun h => hx (h _ le_rfl)
  let b := QGCT.Prefix.cutoff D x.length
  have ht := ((QGCT.Prefix.infinite D).mpr hn).sdiff (Set.finite_Iic b)
  obtain ⟨J,hJ,hk⟩ := ht.exists_subset_card_eq k
  apply gain_of_absent hk
  intro a ha
  obtain ⟨⟨n,rfl⟩,hu⟩ := hJ ha
  exact ⟨Set.mem_range_self _,absent_after hd (lt_of_not_ge hu)⟩

theorem reverse_iff (D : Description) (hp : D.language ∈ Cslib.Complexity.P encBits) :
    (∀ k, Gain D sat k) ↔ YonedaAI.UniformGoal := by
  rw [unbounded_gain,uniform_sat]
  exact ⟨And.right,fun hn => ⟨fun he => hn (he.symm ▸ hp),hn⟩⟩

theorem finite_only (N : ℕ) :
    (∀ k, ∃ T, Additional (program N T) k) ∧
      ¬∃ T, ∀ k, Additional (program N T) k := by
  refine ⟨many_additional N,?_⟩
  rintro ⟨T,h⟩
  exact ((unbounded_gain _ _).mp h).2 (program_poly N T)

/-! ## The actual comparison table in a bounded budget band -/

def EqualBand (D : Description) (B : ℕ) :=
  ∀ C ≤ B, ∀ M (K : Type) [Field K], grid D C M K = grid sat C M K

def ExactIndex (B : ℕ) := ∃ i : Fin B, QGCT.Uniform.Search.base i.val = sat.language

theorem band_of_failure (hs : Same D sat m) (hf : ¬ Fits sat B m) :
    EqualBand D B := by
  intro C hc M K _
  ext i j
  rw [QGCT.Prefix.entry,QGCT.Prefix.entry]
  rcases le_total j.val m with hj|hj
  · rw [hs.cost hj]
  have hu : B < QGCT.Prefix.cutoff sat m := lt_of_not_ge (mt
    (QGCT.Prefix.cutoff_le sat B m).mp hf)
  have hi : i.val ≤ B := (Nat.le_of_lt_succ i.isLt).trans hc
  have h₁ : i.val < QGCT.Prefix.cutoff D j.val :=
    (hi.trans_lt hu).trans_le ((hs.cost le_rfl).symm.le.trans (QGCT.Prefix.cutoff_mono D hj))
  have h₂ := (hi.trans_lt hu).trans_le (QGCT.Prefix.cutoff_mono sat hj)
  rw [ite_eq_right h₁.not_ge,ite_eq_right h₂.not_ge]

theorem EqualBand.fits (h : EqualBand D B) (m : ℕ) : Fits D B m ↔ Fits sat B m := by
  have he := congrArg (fun X => X (Fin.last B) (Fin.last m)) (h B le_rfl m ℚ)
  simp only [grid,Matrix.of_apply,Fin.val_last] at he
  by_cases h₁ : Fits D B m <;> by_cases h₂ : Fits sat B m <;> simp [h₁,h₂] at he ⊢

/-- After a finite common prefix, comparison agreement at every length
through budget B holds precisely when that budget contains no SAT
decider. This includes the original, unaugmented grid. -/
theorem band (B : ℕ) : ∃ L, ∀ D : Description, Same D sat L →
    D.language ≠ sat.language → (EqualBand D B ↔ ¬ ExactIndex B) := by
  by_cases he : ExactIndex B
  swap
  · obtain ⟨m,hm⟩ := not_forall.mp (mt (compact sat B).mp he)
    exact ⟨m,fun _ hs _ => ⟨fun _ => he,fun _ => band_of_failure hs hm⟩⟩
  have ht (i : Fin B) : ∃ m, Matches sat m i.val →
      QGCT.Uniform.Search.base i.val = sat.language := by
    by_cases h : QGCT.Uniform.Search.base i.val = sat.language
    · exact ⟨0,fun _ => h⟩
    obtain ⟨m,hm⟩ := not_forall.mp (mt (fixed_index sat i.val).mp h)
    exact ⟨m,fun h => False.elim (hm h)⟩
  choose t ht using ht
  refine ⟨univ.sup t,?_⟩
  intro D hs hd
  refine ⟨fun h _ => ?_,fun hn => False.elim (hn he)⟩
  obtain ⟨i,hi⟩ := (compact D B).mp (fun n => (h.fits n).mpr ((compact sat B).mpr he n))
  have hm : Matches sat (t i) i.val := by
    intro x hx
    exact ((fixed_index D i.val).mpr hi _ x hx).trans
      (hs x (hx.trans (le_sup (f := t) (mem_univ i))))
  exact hd (hi.symm.trans (ht i hm))

/-! ## Simultaneous guarantees for the same verifier and same program -/

theorem program_keeps (N : ℕ) (T : Finset ℕ) : Keeps screen N (program N T) := by
  have hk := preserved (pinned_poly N T) N
  exact ⟨hk.length,fun x hx => hk.promise x (by simp [pinned,protectedRow,hx]),hk.single,
    hk.first,hk.pairs,hk.orbit⟩

theorem before (N : ℕ) (T : Finset ℕ) : Same (program N T) sat N := by
  intro x hx
  have hk := program_keeps N T
  rw [Description.accepts,Description.accepts,hk.length,sat_length]
  simp only [hk.first x hx]

theorem subset_program (N : ℕ) (T : Finset ℕ) (x : Word) (hx : x ∈ sat.language) :
    x ∈ (program N T).language :=
  (program_iff ..).mpr ⟨(witness_iff ..).mpr (fun _ => hx),fun _ => hx⟩

theorem program_error (N : ℕ) (T : Finset ℕ) (n : ℕ) :
    error (program N T) n ≤ error (model N) n := by
  refine le_trans ?_ (witness_error N n)
  apply QGCT.Deletion.density_mono
  intro x hx
  obtain ⟨w,hw⟩ := hx
  by_cases he : extra T x = true
  · have hs : pinned N T x = true := by simp [pinned,he]
    exact False.elim (hw ((preserved (pinned_poly N T) N).promise x hs w))
  refine ⟨w,?_⟩
  simp only [program,witness,preserve,adjust_check,change,cover,pinned,
    Bool.eq_false_iff.mpr he,Bool.or_false] at hw ⊢
  exact hw

theorem canonical_errors (N : ℕ) (T : Finset ℕ) :
    ∀ᶠ n in atTop, Exceptions (program N T) n := by
  filter_upwards [eventually_ge_atTop ((encCNF missing).length+639+
    8*max (cap N) (T.sup id))] with n hn
  let l := n-((encCNF missing).length+(8*deficit n+19))
  have hl : 620 ≤ l := by unfold l deficit; omega
  have hd : cap N ≤ deficit n := by unfold deficit; omega
  refine ⟨fun i => encCNF (forbidden l i),?_,?_⟩
  · intro i j h
    have he := encCNF.injective h
    simp only [forbidden,List.append_cancel_left_eq,QGCT.Catalog.Split.atom,
      List.cons.injEq,Prod.mk.injEq] at he
    exact QGCT.Catalog.Split.number_inj he.1.1.1
  intro i
  obtain ⟨hy,hz⟩ := witness_wrong hd l i
  refine ⟨?_,⟨_,rfl⟩,(program_iff ..).mpr ⟨hy,?_⟩,hz⟩
  · rw [forbidden_length hl]
    unfold l deficit
    omega
  intro h
  have hu : T.sup id ≤ deficit n := by unfold deficit; omega
  have hh : (canonicalCore (encCNF (forbidden l i))).length ≤ T.sup id := le_sup (f := id) h
  have := core_length l i
  omega

theorem program_evidence (N B L : ℕ) (T : Finset ℕ) (hL : N ≤ L)
    {w : ℕ → ℝ} (hw : Integrable w) {ε : ℝ} (hε : loss w (model L) < ε) :
    ∃ i, Evidence N B w ε (program L T) i := by
  obtain ⟨i,hi,he⟩ := exists_setOf_pIndexed_eq (program_poly L T) B
  have hm : ∀ m, Matches (program L T) m i := (fixed_index _ _).mpr he
  have hk := program_keeps L T
  have hh (n : ℕ) := mul_le_mul_of_nonneg_left (program_error L T n) (hw.1 n)
  have hs : Summable (fun n => w n * error (program L T) n) :=
    .of_nonneg_of_le (fun n => mul_nonneg (hw.1 n) (density_nonneg _ _)) hh (loss_summable hw L)
  have hb := Summable.tsum_le_tsum hh hs (loss_summable hw L)
  refine ⟨i,hi,hm,(PrefixGeometry.Orientation.bounded_iff _).mpr (program_poly L T),
    fun _ h => (before L T).cost (h.trans hL),fun m => prefix_le (hm m),
    ⟨hk.length,hk.promise,hk.single,fun x hx => hk.first x (hx.trans hL),hk.pairs,hk.orbit⟩,
    subset_program L T,fun n => (program_error L T n).trans (error_bound L n),hs,
    hb.trans_lt hε,canonical_errors L T,?_⟩
  intro d r b z hr hd l m j j'
  let x := raw (encCNF (units (rangeNames b r) z)) l m j j'
  have hx : screen x = true := by simp [screen,x,raw_guard]
  exact (hm x.length x le_rfl).trans
    ((fixed_extends sat_length hk.length hk.promise x hx).trans (raw_sat hr hd _ _ _ _))

/-- All observations for one clocked index. The old SAT grid appears
twice, once as the comparison family and once in the joint rank test. -/
structure Profile (N B k : ℕ) (w : ℕ → ℝ) (ε : ℝ) (D : Description) (i : ℕ) : Prop where
  replay : Evidence N B w ε D i
  extra_rank : Additional D k
  old_grid : EqualBand D B ↔ ¬ ExactIndex B
  all_ranks : ∀ C ≤ B, ∀ M (K : Type) [Field K],
    (branchGrid D C M K).rank = (branchGrid sat C M K).rank
  invariant : ∀ x y : Word, (reduce (formula x)).Perm (reduce (formula y)) →
    (x ∈ QGCT.Uniform.Search.base i ↔ y ∈ QGCT.Uniform.Search.base i)
  leaf : Leaves (QGCT.Uniform.Search.base i)
  false_positive : ∃ x, Duplicate.clauses x = 4 ∧ x ∈ QGCT.Uniform.Search.base i ∧
    x ∉ sat.language
  threshold : ∀ r c : ℕ, r+6 ≤ c → ∀ q : ℝ, 0 ≤ q →
    (Summable (mass (QGCT.Uniform.Search.base i) c r q) ↔ 2*q^2 < 1)
  grows : ∀ r c : ℕ, r+7 ≤ c → ∀ q : ℝ, 0 ≤ q → 1 ≤ 2*q^2 →
    Tendsto (mass (QGCT.Uniform.Search.base i) c r q) atTop atTop

theorem simultaneous (N B k : ℕ) {w : ℕ → ℝ} (hw : Integrable w)
    {ε : ℝ} (hε : 0 < ε) : ∃ (D : Description) (i : ℕ), Profile N B k w ε D i := by
  obtain ⟨t,ht⟩ := band B
  obtain ⟨M,hM⟩ := finite_prefix B
  obtain ⟨L,hL,hm⟩ := (((loss_tends_to_zero hw).eventually_lt_const hε).and
    (eventually_ge_atTop (max N (max t M)))).exists
  obtain ⟨T,hT⟩ := many_additional L k
  obtain ⟨i,hi⟩ := program_evidence N B L T (by omega) hw hL
  obtain ⟨x,_,_,hc,_,hx,_,hy⟩ := alternatives L 0 T
  have he : (program L T).language ≠ sat.language := by
    intro h
    exact hy (h ▸ hx)
  have hb := before L T
  have ho := ht (program L T) (fun x h => hb x (by omega)) he
  have hr := hM (program L T) sat (hb.cost (Nat.zero_le _))
    (fun x h => hb x (by omega))
  have hw' : ¬QGCT.Deletion.Right (program L T).language x := fun h => hy (h.mp hx)
  refine ⟨_,_,hi,hT,ho,fun C hC m K _ => hr C hC m K,?_,?_,?_,?_,?_⟩
  all_goals rw [(fixed_index _ _).mp hi.single]
  · exact fun _ _ h => same_core L T h
  · exact leaves L T
  · exact ⟨x,hc,hx,hy⟩
  · intro r c h q hq
    have hp := tail_of_error (core_invariant L T).stable (leaves L T)
      (Nat.zero_le _) hw' r c (by omega)
    exact hp.threshold hq
  intro r c h q hq hu
  exact full_growth (core_invariant L T) (leaves L T) hw' (by omega) hq hu

theorem Profile.opposite {w : ℕ → ℝ} {ε : ℝ} (h : Profile N B k w ε D i) :
    (∀ t, Gain D sat t) ↔ YonedaAI.UniformGoal :=
  reverse_iff D ((PrefixGeometry.Orientation.bounded_iff D).mp h.replay.bounded)

theorem Profile.finite {w : ℕ → ℝ} {ε : ℝ} (h : Profile N B k w ε D i) :
    ¬∀ t, Additional D t :=
  fun hh => ((unbounded_gain sat D).mp hh).2
    ((PrefixGeometry.Orientation.bounded_iff D).mp h.replay.bounded)

/-- Requiring the actual comparison band as well as the branching ranks
for each finite budget is exactly the uniform separation question. -/
theorem all_bands (N k : ℕ) {w : ℕ → ℝ} (hw : Integrable w) {ε : ℝ} (hε : 0 < ε) :
    YonedaAI.UniformGoal ↔ ∀ B : ℕ, ∃ (D : Description) (i : ℕ),
      Profile N B k w ε D i ∧ EqualBand D B := by
  rw [uniform_sat,QGCT.Prefix.polynomial]
  constructor
  · intro h B
    obtain ⟨D,i,hp⟩ := simultaneous N B k hw hε
    exact ⟨D,i,hp,hp.old_grid.mpr (fun he => h ⟨B,(compact sat B).mpr he⟩)⟩
  rintro h ⟨B,hB⟩
  obtain ⟨D,i,hp,he⟩ := h B
  exact (hp.old_grid.mp he) ((compact sat B).mp hB)

end Ladder
end QGCT.Cycles.CloudGeometry.Suffix.Cut.Layout.Replay
