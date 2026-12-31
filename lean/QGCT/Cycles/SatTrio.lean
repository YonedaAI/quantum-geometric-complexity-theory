module

public import QGCT.Cycles.SatSelector
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Countable
public import CslibFrontier.Computability.Complexity.Classes.Inclusions
public import CslibFrontier.Computability.Complexity.Classes.EXP.Decidable

/-!
# Maximal finite staircases with no decidable limit

Three alternatives at every length suffice. One alternative may coincide
with the next slice of a prescribed language. Of the two remaining options,
at least one defeats the last feasible bounded program. This is an
existence argument about language classes and finite prefixes.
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

abbrev Key := Option Bool

abbrev Dictionary := Key → Description

def mixture (C : Dictionary) (v : ℕ → Key) : Set (List Bool) :=
  {x | x ∈ (C (v x.length)).language}

def separate (m : ℕ) (C : Dictionary) : Prop :=
  ∀ a b, a ≠ b → separated (C a) (C b) m

def sameSlice (A : Description) (R : Set (List Bool)) (n : ℕ) : Prop :=
  ∀ x : List Bool, x.length = n → (x ∈ A.language ↔ x ∈ R)

variable {m d : ℕ} {C : Dictionary} {v : ℕ → Key} {D : Description}

theorem remaining_pair (hs : separate m C) (R : Set (List Bool)) (hn : m < n) :
    ∃ a b, a ≠ b ∧ ¬sameSlice (C a) R n ∧ ¬sameSlice (C b) R n := by
  have uniq (a b : Key) (hab : a ≠ b) (ha : sameSlice (C a) R n) :
      ¬ sameSlice (C b) R n := by
    intro hb
    obtain ⟨x,hx,he⟩ := hs a b hab n hn
    have h1 := ha x hx
    have h2 := hb x hx
    tauto
  by_cases ha : sameSlice (C none) R n
  · exact ⟨some false,some true,by decide,uniq _ _ (by decide) ha,uniq _ _ (by decide) ha⟩
  by_cases hb : sameSlice (C (some false)) R n
  · exact ⟨none,some true,by decide,ha,uniq _ _ (by decide) hb⟩
  exact ⟨none,some false,by decide,ha,hb⟩

structure Segment (C : Dictionary) (m : ℕ) (v : ℕ → Key) (d : ℕ) (D : Description) : Prop where
  finite : short D
  table : ∀ x w : List Bool, x.length ≤ m+d → w.length = x.length →
    D.check (x,w) = (C (v x.length)).check (x,w)
  jumps : ∀ i < d, cutoff D (m+i) < cutoff D (m+i+1)

def Ramp (C : Dictionary) (m : ℕ) (v : ℕ → Key) : Prop :=
  (∀ n ≤ m, v n = none) ∧ ∀ d, ∃ D, Segment C m v d D

theorem advance (hw : ∀ a, (C a).length = Polynomial.X)
    (hs : separate m C) (R : ℕ → Set (List Bool)) (i : ℕ) (q : State × Key) :
    ∃ r : State × Key, continuesAt (m+i) (current r.1) (current q.1) ∧
      (∀ x w : List Bool, x.length = m+i+1 → w.length = x.length →
        (current r.1).check (x,w) = (C r.2).check (x,w)) ∧
      cutoff (current r.1) (m+i) < cutoff (current r.1) (m+i+1) ∧
      ¬sameSlice (C r.2) (R i) (m+i+1) := by
  obtain ⟨a,b,hab,ha,hb⟩ := remaining_pair hs (R i) (show m < m+i+1 by omega)
  obtain ⟨r,hc,he,hj⟩ := next_choice (hw a) (hw b) (hs _ _ hab) i q.1
  cases ht : r.2
  · refine ⟨(r,a),hc,?_,hj,ha⟩
    simpa only [ht,pick,Bool.false_eq_true,ite_false] using he
  refine ⟨(r,b),hc,?_,hj,hb⟩
  simpa only [ht,pick,ite_true] using he

theorem diagonal_ramp (hw : ∀ a, (C a).length = Polynomial.X)
    (hs : separate m C) (R : ℕ → Set (List Bool)) :
    ∃ v, Ramp C m v ∧ ∀ i, mixture C v ≠ R i := by
  obtain ⟨D,hd,hf,ht⟩ := finite_table m (fun x w => (C none).check (x,w))
  let initial : State × Key := (((⟨D,hd,hf⟩ : {D // short D}),false),none)
  choose next hnext using advance hw hs R
  let seq : ℕ → State × Key := Nat.rec initial next
  let obj (i : ℕ) := current (seq i).1
  let v (n : ℕ) := (seq (n-m)).2
  have hv (n : ℕ) (hn : n ≤ m) : v n = none := by
    unfold v
    rw [Nat.sub_eq_zero_of_le hn]
    rfl
  have last (d : ℕ) : v (m+d+1) = (next d (seq d)).2 := by
    unfold v
    rw [show m+d+1-m = d+1 by omega]
  have hu (d : ℕ) : Segment C m v d (obj d) := by
    induction d with
    | zero =>
      refine ⟨current_short _,?_,by simp⟩
      intro x w hx hw
      rw [hv _ hx]
      exact ht _ _ hx hw
    | succ d ih =>
      have hc : continuesAt (m+d) (obj (d+1)) (obj d) := (hnext d (seq d)).1
      refine ⟨current_short _,?_,?_⟩
      · intro x w hx hw
        by_cases hx' : x.length ≤ m+d
        · exact (hc x w hx' hw).trans (ih.table x w hx' hw)
        have hl : x.length = m+d+1 := by omega
        rw [hl,last d]
        exact (hnext d (seq d)).2.1 x w hl hw
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
      · have hr (j : ℕ) := continues_cutoff (j := j) hc (current_short _).1 (current_short _).1
        rw [hr (j := m+i) (by omega),hr (j := m+i+1) (by omega)]
        exact ih.jumps i hi
      exact (hnext _ (seq _)).2.2.1
  refine ⟨v,⟨hv,fun d => ⟨_,hu d⟩⟩,?_⟩
  intro i hi
  apply (hnext i (seq i)).2.2.2
  intro x hx
  rw [← last i, ← hi]
  change _ ↔ x ∈ (C (v x.length)).language
  rw [hx]

theorem undecidable_ramp (hw : ∀ a, (C a).length = Polynomial.X)
    (hs : separate m C) :
    ∃ v, Ramp C m v ∧ ¬IsDecidable (mixture C v) encBits := by
  obtain ⟨R,hR⟩ := (countable_setOf_isDecidable encBits).exists_eq_range
    ⟨∅,isDecidable_of_mem_EXP (NP_subset_EXP (P_subset_NP empty_mem_P))⟩
  obtain ⟨v,hv,he⟩ := diagonal_ramp hw hs R
  refine ⟨v,hv,fun hh => ?_⟩
  have hm : mixture C v ∈ Set.range R :=
    hR ▸ (show mixture C v ∈ {A | IsDecidable A encBits} from hh)
  obtain ⟨i,hi⟩ := hm
  exact he i hi.symm

theorem Segment.rows_eq (hr : Segment C m v d D) (hn : n ≤ m+d) :
    rows D n = rows (C (v n)) n := by
  funext x w
  have hh := hr.table (List.ofFn x) (List.ofFn w) (by simpa) (by simp)
  rw [List.length_ofFn] at hh
  exact hh

theorem Ramp.rank_eq (h : Ramp C m v) (hr : Segment C m v d D)
    (hw : (C none).length = Polynomial.X) (K : Type*) [Field K] {c : ℕ}
    (hc : cutoff D (m+d) ≤ c) :
    (grid D c (m+d) K).rank = (grid (C none) c m K).rank + d := by
  have hh : Section D D m (fun _ => false) d D := ⟨hr.finite,fun _ _ _ _ => rfl,hr.jumps⟩
  have he (j : ℕ) (hj : j ≤ m) : cutoff D j = cutoff (C none) j := by
    apply same_prefix_cutoff hr.finite.1 hw
    intro x w hx hlen
    rw [hr.table x w (by omega) hlen, h.1 _ (hx.trans hj)]
  have hg : grid D c m K = grid (C none) c m K := by
    ext i j
    rw [QGCT.Prefix.entry,QGCT.Prefix.entry,he j.val (Nat.le_of_lt_succ j.isLt)]
  rw [hh.rank_eq K hc,hg]

theorem no_uniform_rows (hw : ∀ a, (C a).length = Polynomial.X)
    (hn : ¬IsDecidable (mixture C v) encBits) :
    ¬∃ D : Description, D.length = Polynomial.X ∧ ∀ n, rows D n = rows (C (v n)) n := by
  rintro ⟨D,hd,he⟩
  have eq : mixture C v = D.language := by
    ext x
    have hh := he x.length
    change x ∈ (C (v x.length)).language ↔ x ∈ D.language
    have h1 := short_accepts (hw (v x.length)) x.get
    have h2 := short_accepts hd x.get
    rw [List.ofFn_get] at h1 h2
    rw [h1,h2,hh]
  exact hn (eq.symm ▸ isDecidable_of_mem_EXP (NP_subset_EXP D.in_NP))

end PrefixGeometry

end QGCT.Cycles
