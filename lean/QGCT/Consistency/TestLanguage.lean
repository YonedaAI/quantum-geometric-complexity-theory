module

public import QGCT.Consistency.RegularBound

/-!
# A polynomial language covering the binary and marked tests

Use the certified binary-clause language together with a second
explicit acceptance predicate. The latter evaluates one assignment
given syntactically by positive high-name unit clauses. It cannot
accept an unsatisfiable formula. Agreement on the cleaned-up
marked words follows from the prescribed dark values alone.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Benchmark

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Finset
open _root_.Turing _root_.Turing.MultiTapeTM
open QGCT.Prefix
open QGCT.Deletion
open QGCT.Consistency.Locks
open QGCT.Consistency.Locks.Window

variable {n m p q d r i j k : ℕ} {a b c e : Bool} {x y z : Word}

open QGCT.Consistency.Pruning QGCT.Consistency.Fragment Cslib.Circuits Cslib.Circuits.Boolean

variable {f : Word → Bool} {B : Finset (Fin n)} {u w : BitString n} {l h : Fin n}

open QGCT.Consistency.LocalBits

variable {F : Set Word} {tag : BitString r}


variable {φ : Formula}

def pinnedValue (s : Formula) (v : ℕ) :=
  decide (4 ≤ v) && s.any fun C => C == [(v,true)]

def test (s : Formula) :=
  s.all fun C => C.any fun l => pinnedValue s l.1 == l.2

def sample : Set Word := {x | test (formula x) = true}

def baseline : Set Word := Width.reference ∪ sample

theorem test_poly : ComputableInPolyTime test encCNF encBool := by
  fun_prop [test,pinnedValue]

theorem baseline_poly : baseline ∈ P encBits := by
  obtain ⟨f,hf,he⟩ := Width.reference_poly
  have hv : ComputableInPolyTime formula encBits encCNF := by unfold formula; fun_prop
  refine ⟨_,hf.bool_or' (test_poly.comp hv),?_⟩
  intro x
  simp [baseline,sample,he]

theorem pinnedValue_iff (s : Formula) (v : ℕ) :
    pinnedValue s v = true ↔ 4 ≤ v ∧ [(v,true)] ∈ s := by
  simp [pinnedValue]

theorem dark_small (s : Formula) : Agrees (pinnedValue s) dark := by
  intro v hv
  exact Bool.eq_false_iff.mpr (fun h => hv.not_ge ((pinnedValue_iff _ _).mp h).1)

theorem none_positive (h : CNF.eval dark φ = true) (i : ℕ) : [(i,true)] ∉ φ := by
  intro hi
  have := List.all_eq_true.mp h _ hi
  simp [Clause.eval,Literal.eval,dark] at this

theorem agrees (tag : BitString r) (h : CNF.eval dark φ = true) (i : Fin r) :
    pinnedValue (locks tag ++ φ) (slot i) = tag i := by
  apply Bool.eq_iff_iff.mpr
  rw [pinnedValue_iff,List.mem_append]
  constructor
  · rintro ⟨_,h|hh⟩
    · obtain ⟨j,_,he⟩ := List.mem_map.mp h
      have hi := Prod.mk.inj (List.cons.inj he).1
      rw [← slot_injective hi.1]
      exact hi.2
    exact False.elim (none_positive h _ hh)
  intro hi
  exact ⟨big _,Or.inl (List.mem_map.mpr ⟨i,by simp,by simp [pin,hi]⟩)⟩

theorem covers (tag : BitString r) (h : Value x true) : Locks.code tag ++ x ∈ sample := by
  obtain ⟨φ,hx,hv⟩ := h
  let s := locks tag ++ φ
  change test (formula (Locks.code tag ++ x)) = true
  rw [Locks.code,Relay.read_prefix,hx.read]
  change CNF.eval (pinnedValue s) (locks tag ++ φ) = true
  rw [CNF.eval_append,Bool.and_eq_true,lock_values]
  exact ⟨agrees tag (hv _ (fun _ _ => rfl)),hv _ (dark_small _)⟩

theorem sound (x : Word) (h : x ∈ baseline) : x ∈ Prefix.sat.language := by
  rcases h with h|h
  · exact ((Width.reference_eq x).mp h).2
  exact (semantics _).mpr ⟨pinnedValue (formula x),h⟩

theorem calibrated : Width.Calibrated baseline := by
  intro x hx
  exact ⟨sound x,fun h => Or.inl ((Width.reference_eq _).mpr ⟨hx,h⟩)⟩

theorem sandwich : Sandwich baseline := by
  refine ⟨?_,sound⟩
  intro x hx
  have hv : (formula x).eval dark = true := hx
  have he : pinnedValue (formula x) = dark := by
    funext v
    exact Bool.eq_false_iff.mpr (fun h => none_positive hv v ((pinnedValue_iff _ _).mp h).2)
  right
  change CNF.eval (pinnedValue (formula x)) (formula x) = true
  rw [he]
  exact hv

theorem marked (tag : BitString r) (n : ℕ) : Tracks (accepts baseline) tag n := by
  intro x a _ h
  apply Bool.eq_iff_iff.mpr
  rw [accepts_iff]
  exact ⟨fun hh => (LocalBits.truth tag h).mp (sound _ hh),
    fun he => Or.inr (covers tag (he ▸ h.1))⟩

def positive : Formula := [[(0,true),(1,true),(2,true)]]

theorem misses : encCNF positive ∈ Prefix.sat.language ∧ encCNF positive ∉ baseline := by
  have he : formula (encCNF positive) = positive := cnfDecoder.decode_enc _
  constructor
  · apply (semantics _).mpr
    rw [he]
    exact ⟨fun _ => true,by decide⟩
  rintro (h|h)
  · have hh := ((Width.reference_eq _).mp h).1
    unfold Width.Binary at hh
    rw [he] at hh
    simp [positive] at hh
  change test (formula (encCNF positive)) = true at h
  rw [he] at h
  exact (by decide : test positive ≠ true) h

end QGCT.Consistency.Benchmark
