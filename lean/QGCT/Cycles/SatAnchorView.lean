module

public import QGCT.Cycles.SatAnchorFamily

/-!
# Joint comparison retaining the payload, witness and membership bit

Every function of the entire retained tuple may be marked simultaneously.
The same row permutation works for the original and restricted answers.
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

namespace Anchor

open Cslib.Logic.PL
open QGCT.Catalog.Split (atom concat atom_length)
variable {B D : Description}

abbrev View (S : Finset (Fin n)) :=
  (↥S → Bool) × List Bool × BitString n × Bool × Bool

def view (D : Description) (S : Finset (Fin n)) (u : Pair n n) : View S :=
  ((fun i => u.1 i.val),data (List.ofFn u.1),u.2,member (List.ofFn u.1),rows D n u.1 u.2)

def sameView (B : Description) (S : Finset (Fin n)) :=
  ∃ π : Equiv.Perm (Pair n n), ∀ u, view sat S u = view (compare B) S (π u)

theorem move_data {x w : List Bool} (j : ℕ) (h : event B x w = true) :
    data x = data (move j x) ∧ member x = member (move j x) := by
  have he {y : List Bool} (h : event B y w = true) : member y = true := by
    obtain ⟨a,z,v,rfl,hz,_⟩ := (event_iff ..).mp h
    exact (member_iff _).mpr ⟨_,_,rfl,hz⟩
  refine ⟨?_,(he h).trans (he (event_move j h).1).symm⟩
  rw [move,data_pack]

theorem view_criterion (B : Description) (S : Finset (Fin n)) :
    sameView B S ↔ ¬(active B n ∧ covers n S) := by
  constructor
  · rintro ⟨π,hπ⟩
    apply (matching_criterion ..).mp
    rw [matching_iff]
    refine ⟨π,fun u => ?_⟩
    exact ⟨congrArg (fun z => z.2.2.2.2) (hπ u),
      fun i hi => congrArg (fun z => z.1 ⟨i,hi⟩) (hπ u)⟩
  intro hn
  by_cases ha : active B n
  · have hs : ¬ covers n S := fun hc => hn ⟨ha,hc⟩
    unfold covers at hs
    push Not at hs
    obtain ⟨j,hj,hp⟩ := hs
    refine ⟨(involution B j).toPerm,fun u => ?_⟩
    have he : data (List.ofFn u.1) = data (List.ofFn (exchange B j u).1) ∧
        member (List.ofFn u.1) = member (List.ofFn (exchange B j u).1) := by
      by_cases ha : event B (List.ofFn u.1) (List.ofFn u.2) = true
      · rw [exchange_word _ _ ha]
        exact move_data _ ha
      rw [exchange_idle _ _ ha]
      exact ⟨rfl,rfl⟩
    exact Prod.ext (funext fun i => exchange_bit B j u (hp i i.property))
      (Prod.ext he.1 (Prod.ext (exchange_snd B j u).symm (Prod.ext he.2 (exchange_out _ hj u))))
  refine ⟨1,fun u => ?_⟩
  rw [view,view,inactive ha]
  rfl

theorem sameView.trimmed {S : Finset (Fin n)} (h : sameView B S) :
    matching (rows (trim sat) n) (rows (trim (compare B)) n) S := by
  obtain ⟨π,hπ⟩ := h
  rw [matching_iff]
  exact ⟨π,fun u => ⟨congrArg (fun z : View S => z.2.2.2.1 && z.2.2.2.2) (hπ u),
    fun i hi => congrArg (fun z => z.1 ⟨i,hi⟩) (hπ u)⟩⟩

theorem low_view (B : Description) {S : Finset (Fin n)} (hs : S.card < count n) :
    sameView B S :=
  (view_criterion ..).mpr fun h => hs.not_ge (width_lower h.2)

open FiniteField PowerSeries QGCT.Langlands QGCT.Langlands.Arithmetic

variable {k : Type*} [Field k] [Fintype k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {a : ℕ} [NeZero a] {H : Subgroup (Gal(Extension k p a / k))}
    [Fintype (Gal(Extension k p a / k) ⧸ H)] [DecidableEq (Gal(Extension k p a / k) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s t : CosetSection H)


theorem sameView.joint {S : Finset (Fin n)} (hv : sameView B S)
    {L : Type*} (F : View S → L → Bool) (T : Finset L) :
    SimultaneousFrob h s (F ∘ view sat S) (F ∘ view (compare B) S) T := by
  obtain ⟨π,hπ⟩ := hv
  rw [simultaneousFrob_iff_match]
  exact ⟨π,fun u i _ => congrArg (fun x => F x i) (hπ u)⟩

theorem trimmed_hidden (B : Description) {S : Finset (Fin n)} (hs : S.card < count n) :
    SimultaneousFrob h s (readout (rows (trim sat) n))
      (readout (rows (trim (compare B)) n)) (insertNone S) :=
  (simultaneous_iff h s _ _ _).mpr (low_view B hs).trimmed

theorem hidden_degree (d : ℕ) :
    ∃ B : Description, B.length = Polynomial.X ∧ (trim (compare B)).language ∈ P encBits ∧
      (trim (compare B)).language ∉ DTIME encBits (· ^ d) ∧
      ∀ n, ∀ S : Finset (Fin n), S.card < count n →
        SimultaneousFrob h s (readout (rows (trim sat) n))
          (readout (rows (trim (compare B)) n)) (insertNone S) := by
  obtain ⟨B,hB,hp,hn⟩ := restricted_degree d
  exact ⟨B,hB,hp,hn,fun _ _ hs => trimmed_hidden h s B hs⟩

theorem hidden_complete :
    (trim sat).language ∈ P encBits ∧ NPComplete encBits (trim (compare sat)).language ∧
      ∀ n, ∀ S : Finset (Fin n), S.card < count n →
        SimultaneousFrob h s (readout (rows (trim sat) n))
          (readout (rows (trim (compare sat)) n)) (insertNone S) :=
  ⟨reference_poly,restricted_complete,fun _ _ hs => trimmed_hidden h s sat hs⟩

end Anchor

end PrefixGeometry

end QGCT.Cycles
