module

public import QGCT.Cycles.SatArithmetic

/-!
# A sharp proper-marking obstruction for a one-bit extension of SAT

Two fixed uniform polynomial verifiers with witness length n have identical
joint measurements after omitting any one input coordinate, even with all
witness bits present. Their full counts differ by exactly one per input.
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

def special (n : ℕ) : BitString n := fun _ => true

theorem full_ofFn (w : BitString n) :
    fullWitness (List.ofFn w) = true ↔ w = special n := by
  rw [full_iff]
  simp [special, funext_iff]

theorem special_value (flip : Bool) (x : BitString (n+1)) :
    rows (tagged flip) (n+1) x (special (n+1)) =
      (parityBit (List.ofFn x) ^^ flip) := by
  have hh : (List.ofFn (special (n+1))).headD false = true := by
    rw [List.ofFn_succ]
    rfl
  change taggedCheck flip _ = _
  simp only [taggedCheck, hh, ite_true, (full_ofFn _).mpr rfl, Bool.and_true]

theorem elsewhere (x w : BitString n) (hw : w ≠ special n) :
    rows (tagged false) n x w = rows (tagged true) n x w := by
  have hf : fullWitness (List.ofFn w) = false := by
    rw [Bool.eq_false_iff, ne_eq, full_ofFn]
    exact hw
  change taggedCheck false _ = taggedCheck true _
  simp [taggedCheck,hf]

theorem special_iff (x w : BitString (n+1)) :
    rows (tagged false) (n+1) x w ≠ rows (tagged true) (n+1) x w ↔
    w = special (n+1) := by
  constructor
  · exact fun hh => by_contra (fun hn => hh (elsewhere x w hn))
  rintro rfl
  simp [special_value]

theorem tagged_proper (n : ℕ) : proper (rows (tagged false) n) (rows (tagged true) n) := by
  cases n with
  | zero => exact fun j => Fin.elim0 j
  | succ n =>
    apply proper_of_parity
    rintro w ⟨x,hx⟩
    obtain rfl := (special_iff _ _).mp hx
    exact ⟨false,fun y => by simp [special_value]⟩

theorem one_error (x : BitString (n+1)) :
    (univ.filter fun w => rows (tagged false) (n+1) x w ≠
      rows (tagged true) (n+1) x w).card = 1 := by
  rw [Finset.card_eq_one]
  exact ⟨special (n+1), by ext; simp [special_iff]⟩

def accepted (f : Predicate n r) (x : BitString n) := univ.filter fun w => f x w = true

theorem count_difference (x : BitString (n+1)) :
    let a := (accepted (rows (tagged false) (n+1)) x).card
    let b := (accepted (rows (tagged true) (n+1)) x).card
    if parityBit (List.ofFn x) then a = b + 1 else b = a + 1 := by
  dsimp only
  let A := accepted (rows (tagged false) (n+1)) x
  let B := accepted (rows (tagged true) (n+1)) x
  have hi (w : BitString (n+1)) (hw : w ≠ special (n+1)) : w ∈ A ↔ w ∈ B := by
    simp [A, B, accepted, elsewhere x w hw]
  cases he : parityBit (List.ofFn x)
  · have ha : special (n+1) ∉ A := by simp [A, accepted, special_value, he, -List.ofFn_succ]
    have hb : B = insert (special (n+1)) A := by
      ext w
      by_cases hw : w = special (n+1)
      · simp [B, accepted, hw, special_value, he, -List.ofFn_succ]
      simp [hw, hi w hw]
    exact (congrArg Finset.card hb).trans (card_insert_of_notMem ha)
  have hb : special (n+1) ∉ B := by simp [B, accepted, special_value, he, -List.ofFn_succ]
  have ha : A = insert (special (n+1)) B := by
    ext w
    by_cases hw : w = special (n+1)
    · simp [A, accepted, hw, special_value, he, -List.ofFn_succ]
    simp [hw, hi w hw]
  exact (congrArg Finset.card ha).trans (card_insert_of_notMem hb)

theorem no_full_matching (n : ℕ) :
    ¬ matching (rows (tagged false) (n+1)) (rows (tagged true) (n+1)) univ := by
  intro hm
  let x : BitString (n+1) := fun _ => false
  have he := same_counts hm x
  have hd := count_difference x
  dsimp only [accepted] at hd
  split at hd <;> omega

theorem tagged_matching_iff (S : Finset (Fin (n+1))) :
    matching (rows (tagged false) (n+1)) (rows (tagged true) (n+1)) S ↔ S ≠ univ := by
  constructor
  · rintro h rfl
    exact no_full_matching n h
  intro hs
  obtain ⟨j,hj⟩ : ∃ j, j ∉ S := by
    by_contra! h
    exact hs (Finset.eq_univ_of_forall h)
  obtain ⟨π,hπ⟩ := tagged_proper _ j
  rw [matching_iff]
  refine ⟨π, fun u => ⟨hπ u none (by simp [inputMark]), ?_⟩⟩
  intro i hi
  have hn : i ≠ j := by rintro rfl; exact hj hi
  exact hπ u (inputMark i) (by simp [inputMark,hn])

theorem one_pool_rigid {f g : Predicate n r} {j : Fin n}
    (h : agrees f g {a | a ≠ inputMark j}) {x : BitString n} {w : BitString r}
    (he : f (toggle j x) w = f x w) : f x w = g x w := by
  obtain ⟨π,hπ⟩ := h
  obtain ⟨⟨y,v⟩,hy⟩ := π.surjective (x,w)
  have ho : f y v = g (π (y,v)).1 (π (y,v)).2 := hπ (y,v) none (by simp [inputMark])
  rw [hy] at ho
  have hv : v = w := by
    funext i
    have hi : v i = (π (y,v)).2 i := hπ (y,v) (some (.inr i)) (by simp [inputMark])
    rw [hy] at hi
    exact hi
  subst v
  have hp (i : Fin n) (hi : i ≠ j) : x i = y i := by
    have ht : y i = (π (y,w)).1 i := hπ (y,w) (inputMark i) (by simp [inputMark,hi])
    rw [hy] at ht
    exact ht.symm
  rcases same_or_toggle hp with rfl|rfl
  · exact ho
  exact he.symm.trans ho

/-- At the actual verifier, two separate pools suffice if witnesses are marked.
The leading-zero face is entirely rejecting. The second omitted bit lies
tangent to this face, fixing it before the first bit is restored. -/
theorem two_pool_rigid {g : Predicate (n+1) (n+1)} {j : Fin (n+1)} (hj : j ≠ 0)
    (h0 : agrees (rows sat (n+1)) g {a | a ≠ inputMark 0})
    (hj' : agrees (rows sat (n+1)) g {a | a ≠ inputMark j}) : rows sat (n+1) = g := by
  have hg (x : BitString (n+1)) (w : BitString (n+1)) (hx : x 0 = false) :
      g x w = false := by
    have he : toggle j x 0 = false := by simp [toggle, Ne.symm hj, hx]
    rw [← one_pool_rigid hj' (x := x) (w := w)
      ((leading_false _ he w).trans (leading_false _ hx w).symm)]
    exact leading_false _ hx w
  obtain ⟨π,hπ⟩ := h0
  funext x w
  by_cases hx : x 0 = false
  · exact (leading_false x hx w).trans (hg x w hx).symm
  have map_y (y : BitString (n+1)) :
      π (y,w) = (y,w) ∨ π (y,w) = (toggle 0 y,w) := by
    have hw : (π (y,w)).2 = w := by
      funext i
      exact (hπ (y,w) (some (.inr i)) (by simp [inputMark])).symm
    have hi (i) (hi : i ≠ 0) : y i = (π (y,w)).1 i :=
      hπ (y,w) (inputMark i) (by simp [inputMark,hi])
    rcases same_or_toggle hi with he|he
    · exact .inl (Prod.ext he hw)
    exact .inr (Prod.ext he hw)
  have out (y) : rows sat (n+1) y w = g (π (y,w)).1 (π (y,w)).2 :=
    hπ (y,w) none (by simp [inputMark])
  have ho := out x
  rcases map_y x with he|he
  · rw [he] at ho
    exact ho
  have ht : toggle 0 x 0 = false := by simp [toggle,hx]
  have hb := out (toggle 0 x)
  rcases map_y (toggle 0 x) with hf|hf
  · exact (toggle_ne 0 x (congrArg Prod.fst (π.injective (hf.trans he.symm)))).elim
  rw [he] at ho
  rw [hf,toggle_twice] at hb
  exact ho.trans ((hg _ w ht).trans ((leading_false _ ht w).symm.trans hb))

open FiniteField PowerSeries QGCT.Langlands QGCT.Langlands.Arithmetic

variable {k : Type*} [Field k] [Fintype k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {a : ℕ} [NeZero a] {H : Subgroup (Gal(Extension k p a / k))}
    [Fintype (Gal(Extension k p a / k) ⧸ H)] [DecidableEq (Gal(Extension k p a / k) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s t : CosetSection H)

theorem tagged_frobenius (S : Finset (Fin (n+1))) :
    SimultaneousFrob h s (readout (rows (tagged false) (n+1)))
      (readout (rows (tagged true) (n+1))) (insertNone S) ↔ S ≠ univ := by
  rw [simultaneous_iff, tagged_matching_iff]

theorem tagged_all_witnesses (T : Finset (Coordinates n n)) (j : Fin n)
    (hj : inputMark j ∉ T) :
    SimultaneousFrob h s (label (rows (tagged false) n))
      (label (rows (tagged true) n)) T := by
  rw [simultaneousFrob_iff_match]
  obtain ⟨π,hπ⟩ := tagged_proper n j
  exact ⟨π,fun u i hi => hπ u i (show i ≠ inputMark j by rintro rfl; exact hj hi)⟩

theorem two_frob_rigid {g : Predicate (n+1) (n+1)} {j : Fin (n+1)} (hj : j ≠ 0)
    (h0 : SimultaneousFrob h s (label (rows sat (n+1))) (label g)
      (univ.erase (inputMark 0)))
    (hj' : SimultaneousFrob h s (label (rows sat (n+1))) (label g)
      (univ.erase (inputMark j))) : rows sat (n+1) = g := by
  apply two_pool_rigid hj
  · obtain ⟨π,hπ⟩ := (simultaneousFrob_iff_match h s _ _ _).mp h0
    exact ⟨π,fun u i hi => hπ u i (mem_erase.mpr ⟨hi,mem_univ i⟩)⟩
  obtain ⟨π,hπ⟩ := (simultaneousFrob_iff_match h s _ _ _).mp hj'
  exact ⟨π,fun u i hi => hπ u i (mem_erase.mpr ⟨hi,mem_univ i⟩)⟩

end PrefixGeometry

end QGCT.Cycles
