module

public import QGCT.Cycles.SatTrio
public import QGCT.Cycles.SatSignal

/-!
# An undecidable limit invisible to all subthreshold SAT markings

Each slice is exactly one of three fixed polynomial verifiers. Each finite
prefix comes from a single verifier of a finite language. Nevertheless the
limit of these prefixes need not have a decidable existential language.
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

def opposite : Description where
  length := Polynomial.X
  check p := if face p.1 then !parityBit p.1 else sat.check p
  efficient := (face_computable.comp (ComputableInPolyTime.fst _ _)).ite'
    (ComputableInPolyTime.bool_not.comp
      (parity_computable.comp (ComputableInPolyTime.fst _ _))) sat.efficient

def family : Dictionary
  | none => sat
  | some false => rival
  | some true => opposite

theorem family_length (a : Key) : (family a).length = Polynomial.X := by
  rcases a with _|(_|_) <;> rfl

def flag (a : Key) (t : Bool) :=
  match a with
  | none => true
  | some b => t ^^ b

theorem distinct_flags : ∀ a b : Key, a ≠ b → ∃ t, flag a t ≠ flag b t := by decide

def specimen (n : ℕ) (t : Bool) :=
  let w := List.replicate (n-5) true
  header (parityBit w ^^ t) ++ w

theorem specimen_length (hn : 5 ≤ n) (t : Bool) : (specimen n t).length = n := by
  simp [specimen,header]
  omega

theorem specimen_flag (a : Key) (n : ℕ) (t : Bool) :
    specimen n t ∈ (family a).language ↔ flag a t = true := by
  let x := specimen n t
  have hx : face x = true := (face_header _ _).mpr (padding_closed _)
  have he : parityBit x = t := by
    let w := List.replicate (n-5) true
    change parityBit (true :: (parityBit w ^^ t) :: false :: true :: false :: w) = t
    simp only [parity_cons]
    cases parityBit w <;> cases t <;> rfl
  rcases a with _|(_|_)
  · exact iff_of_true (mem_on_face hx) rfl
  · exact (rival_face_iff hx).trans (by simp [flag,he])
  change x ∈ opposite.language ↔ _
  rw [Description.accepts, show opposite.length = Polynomial.X from rfl, Polynomial.eval_X]
  have hc (w : List Bool) : opposite.check (x,w) = !parityBit x := ite_eq_left hx
  have ht : ∃ w : List Bool, w.length = x.length := ⟨x,rfl⟩
  simp only [hc,he,exists_and_right,ht,true_and,flag]
  simp

theorem family_separate : separate 4 family := by
  intro a b hab n hn
  obtain ⟨t,h⟩ := distinct_flags a b hab
  refine ⟨specimen n t,specimen_length hn t,?_⟩
  rw [specimen_flag,not_iff_not.mpr (specimen_flag b n t)]
  cases ha : flag a t <;> cases hb : flag b t <;> simp_all

def invert (j : Fin n) (p : Pair n n) : Pair n n :=
  if inside p.1 then (toggle j p.1,p.2) else p

theorem invert_involutive {j : Fin n} (hj : freePosition j) :
    Function.Involutive (invert j) := by
  rintro ⟨x,w⟩
  by_cases hx : inside x
  · have ht : inside (toggle j x) := (face_toggle x hj).trans hx
    simp only [invert,hx,ht,ite_true,toggle_twice]
  simp only [invert,hx,ite_false]

theorem opposite_matching {S : Finset (Fin n)} {j : Fin n} (hj : freePosition j)
    (hi : j ∉ S) : matching (rows rival n) (rows opposite n) S := by
  rw [matching_iff]
  refine ⟨(invert_involutive hj).toPerm, fun u => ⟨?_,?_⟩⟩
  · change rows rival n u.1 u.2 = rows opposite n (invert j u).1 (invert j u).2
    by_cases hx : inside u.1
    · have ht : inside (toggle j u.1) := (face_toggle u.1 hj).trans hx
      have he (w : BitString n) : rows opposite n (toggle j u.1) w =
          !parityBit (List.ofFn (toggle j u.1)) := ite_eq_left ht
      rw [invert,ite_eq_left hx,rival_on_face hx]
      exact (he _).symm ▸ (by rw [toggle_parity,Bool.not_not])
    have he : rows opposite n u.1 u.2 = rows sat n u.1 u.2 :=
      ite_eq_right (t := !parityBit (List.ofFn u.1)) hx
    rw [invert,ite_eq_right hx,he,rival_off_face hx]
  intro i h
  change u.1 i = (invert j u).1 i
  have hn : i ≠ j := by rintro rfl; exact hi h
  unfold invert
  split <;> simp [toggle,hn]

theorem matching_trans {f g u : Predicate n r} {S : Finset (Fin n)}
    (h1 : matching f g S) (h2 : matching g u S) : matching f u S := by
  obtain ⟨π,hπ⟩ := h1
  obtain ⟨σ,hσ⟩ := h2
  exact ⟨π.trans σ, fun p i hi => (hπ p i hi).trans (hσ (π p) i hi)⟩

theorem family_match (a : Key) {S : Finset (Fin n)} (hs : S.card < n/2-1) :
    matching (rows sat n) (rows (family a) n) S := by
  rcases a with _|(_|_)
  · exact ⟨1,fun _ _ _ => rfl⟩
  · exact rival_matching hs
  obtain ⟨j,hi,hj⟩ := missing_free hs
  exact matching_trans (rival_matching hs) (opposite_matching hj hi)

theorem hidden_limit : ∃ v, Ramp family 4 v ∧
    ¬IsDecidable (mixture family v) encBits ∧ mixture family v ∉ NP encBits ∧
    (¬∃ D : Description, D.length = Polynomial.X ∧ ∀ n, rows D n = rows (family (v n)) n) := by
  obtain ⟨v,hv,he⟩ := undecidable_ramp family_length family_separate
  exact ⟨v,hv,he,fun hp => he (isDecidable_of_mem_EXP (NP_subset_EXP hp)),
    no_uniform_rows family_length he⟩

theorem padded_family (a : Key) (x : List Bool) :
    padding ++ x ∈ (family a).language ↔ padding ++ x ∈ sat.language := by
  rcases a with _|(_|_)
  · rfl
  · exact padded_rival _
  change padding ++ x ∈ opposite.language ↔ _
  rw [Description.accepts,Description.accepts,show opposite.length = Polynomial.X from rfl,
    sat_length]
  have hh (w : List Bool) : opposite.check (padding ++ x,w) = sat.check (padding ++ x,w) :=
    ite_eq_right (t := !parityBit (padding ++ x)) (Bool.eq_false_iff.mp (pad_off x))
  exact exists_congr fun w => and_congr Iff.rfl (iff_of_eq (congrArg (· = true) (hh w)))

theorem family_complete (a : Key) : NPComplete encBits (family a).language := by
  have hc : NPComplete encBits sat.language := by rw [sat_language]; exact complete
  refine ⟨Description.in_NP _,hc.2.trans ⟨fun x => padding ++ x, by fun_prop,fun x => ?_⟩⟩
  exact (padded_mem x).symm.trans (padded_family a x).symm

theorem mixture_reduction (v : ℕ → Key) :
    PolyTimeReducible encBits encBits sat.language (mixture family v) := by
  refine ⟨fun x => padding ++ x,by fun_prop,fun x => ?_⟩
  exact (padded_mem x).symm.trans (padded_family (v (padding ++ x).length) x).symm

theorem dictionary_PPoly (C : Dictionary) (v : ℕ → Key) (h : sat.language ∈ PPolyOn encBits) :
    mixture C v ∈ PPolyOn encBits := by
  let part (a : Key) : Set (List Bool) :=
    {x | x ∈ (C a).language} ∩ {x | v x.length = a}
  have hc : NPComplete encBits sat.language := by rw [sat_language]; exact complete
  have hp (a : Key) : part a ∈ PPolyOn encBits := by
    apply PPolyOn.inf ((hc.2.reduce (C a).in_NP).mem_PPolyOn h)
    have hs : {x : List Bool | v x.length = a} = byLength (fun i => decide (v i ≠ a)) := by
      ext x
      simp [byLength,permission]
    rw [hs]
    exact byLength_small _
  have he : mixture C v = part none ∪ part (some false) ∪ part (some true) := by
    ext x
    simp only [mixture,part,Set.mem_ofPred_eq,Set.mem_union,Set.mem_inter_iff]
    rcases hh : v x.length with _|(_|_) <;> simp
  rw [he]
  exact PPolyOn.sup (PPolyOn.sup (hp _) (hp _)) (hp _)

theorem mixture_PPoly (v : ℕ → Key) :
    mixture family v ∈ PPolyOn encBits ↔ sat.language ∈ PPolyOn encBits :=
  ⟨(mixture_reduction v).mem_PPolyOn,dictionary_PPoly family v⟩

open FiniteField PowerSeries QGCT.Langlands QGCT.Langlands.Arithmetic

variable {k : Type*} [Field k] [Fintype k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {a : ℕ} [NeZero a] {H : Subgroup (Gal(Extension k p a / k))}
    [Fintype (Gal(Extension k p a / k) ⧸ H)] [DecidableEq (Gal(Extension k p a / k) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s t : CosetSection H)

theorem hidden_limit_arithmetic :
    ∃ v, Ramp family 4 v ∧ ¬IsDecidable (mixture family v) encBits ∧
      (mixture family v ∈ PPolyOn encBits ↔ sat.language ∈ PPolyOn encBits) ∧
      (∀ n, ∀ S : Finset (Fin n), S.card < n/2-1 →
        SimultaneousFrob h s (readout (rows sat n)) (readout (rows (family (v n)) n))
          (insertNone S)) ∧
      ∀ d, ∃ D : Description, Segment family 4 v d D ∧ D.language ∈ P encBits ∧
        ∀ c, cutoff D (4+d) ≤ c →
          (grid D c (4+d) ℂ).rank = (grid sat c 4 ℂ).rank + d := by
  obtain ⟨v,hv,he,_⟩ := hidden_limit
  refine ⟨v,hv,he,mixture_PPoly v,?_,?_⟩
  · intro n S hs
    exact (simultaneous_iff h s _ _ _).mpr (family_match (v n) hs)
  intro d
  obtain ⟨D,hd⟩ := hv.2 d
  exact ⟨D,hd,hd.finite.2.mem_P,fun c hc => hv.rank_eq hd sat_length _ hc⟩

end PrefixGeometry

end QGCT.Cycles
