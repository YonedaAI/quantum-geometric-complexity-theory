module

public import QGCT.Catalog.SATCut
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListToBits

/-!
# A fixed polynomial-time sublanguage passes every two-name test

Use the original SAT verifier with the literal signs as its only
candidate certificate. Whenever every clause has at most one distinct
literal, a satisfying assignment must agree with all its occurrences.
The resulting language is a proper subset of the fixed SAT language.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

def signs (φ : CNF ℕ) := φ.flatten.map Prod.snd

theorem signs_poly : ComputableInPolyTime signs encCNF encBits := by
  apply ComputableInPolyTime.listToBits.comp (g := signs)
  unfold signs encCNF
  fun_prop

def test (x : List Bool) :=
  SAT.verifier (cnfDecoder.decode x,signs (cnfDecoder.decode x))

def twin : Set (List Bool) := {x | test x = true}

theorem twin_poly : twin ∈ P encBits :=
  ⟨test,SAT.computableInPolyTime_verifier.comp
    (cnfDecoder.computableInPolyTime.prod (signs_poly.comp cnfDecoder.computableInPolyTime)),
    fun _ => Iff.rfl⟩

theorem twin_sound {x : List Bool} (h : x ∈ twin) : x ∈ sat.language := by
  rw [sat_language]
  exact ⟨_,show (cnfDecoder.decode x).eval
    (SAT.assignment (cnfDecoder.decode x) (signs (cnfDecoder.decode x))) = true from h⟩

def Singletons (φ : CNF ℕ) :=
  ∀ c ∈ φ, ∀ l ∈ c, ∀ r ∈ c, l = r

theorem signs_eq {φ : CNF ℕ} (h : Singletons φ)
    {τ : ℕ → Bool} (he : φ.eval τ = true) : signs φ = φ.vars.map τ := by
  rw [signs,CNF.vars,List.map_map]
  apply List.map_congr_left
  intro l hl
  obtain ⟨c,hc,hl⟩ := List.mem_flatten.mp hl
  obtain ⟨r,hr,hr'⟩ := (Clause.eval_eq_true_iff τ c).mp ((CNF.eval_eq_true_iff _ _).mp he c hc)
  rw [h c hc l hl r hr]
  exact hr'.symm

theorem agrees {x : List Bool} (h : Singletons (cnfDecoder.decode x)) :
    x ∈ twin ↔ x ∈ sat.language := by
  refine ⟨twin_sound,?_⟩
  rw [sat_language]
  rintro ⟨τ,hτ⟩
  change (cnfDecoder.decode x).eval
    (SAT.assignment _ (signs (cnfDecoder.decode x))) = true
  rw [signs_eq h hτ]
  exact (CNF.eval_congr fun _ hv => SAT.assignment_vars_map _ τ hv).trans hτ

theorem sample_singletons (p : ℕ) (i j : Name d) :
    Singletons (cnfDecoder.decode (sample p i j)) := by
  rw [decoded_sample]
  intro c hc
  simp only [atom,pad,List.mem_append,List.mem_singleton,List.mem_replicate] at hc
  rcases hc with (rfl|⟨_,rfl⟩)|rfl <;> simp

theorem twin_table (d p : ℕ) : Table twin d p :=
  fun i j => (agrees (sample_singletons p i j)).trans (sample_sat p i j)

theorem twin_strict : ∃ x, x ∈ sat.language ∧ x ∉ twin := by
  let φ : CNF ℕ := [[(0,false),(1,false)],[(0,true),(1,true)]]
  refine ⟨encCNF φ,?_,?_⟩
  · rw [sat_language]
    change cnfDecoder.decode (encCNF φ) ∈ SAT
    rw [cnfDecoder.decode_enc]
    exact ⟨fun a => decide (a = 1),by unfold φ; decide⟩
  change SAT.verifier (cnfDecoder.decode (encCNF φ),signs (cnfDecoder.decode (encCNF φ))) ≠ true
  rw [cnfDecoder.decode_enc]
  unfold φ
  decide

theorem fixed_index :
    ∃ i, Uniform.Search.base i ≠ sat.language ∧
      ∀ x, Singletons (cnfDecoder.decode x) →
        (x ∈ Uniform.Search.base i ↔ x ∈ sat.language) := by
  obtain ⟨i,hi⟩ := Uniform.Search.exhaustive twin_poly
  obtain ⟨x,hx,hx'⟩ := twin_strict
  refine ⟨i,?_,?_⟩
  · intro h
    exact hx' (by rw [← hi,h]; exact hx)
  rw [hi]
  exact fun _ h => agrees h

end QGCT.Catalog.Split
