module

public import QGCT.Consistency.Hybrid

/-!
# The exact width transition for the fixed enumeration

The universal question is already equivalent to forcing an error
at the first ternary clause following an exactly binary prefix.
All clauses use distinct variables internally, all names share one
arbitrarily large encoded width, and the two removable intervals
are adjacent. Width two alone admits polynomial counterexamples.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix QGCT.Deletion

variable {d p q m n b k j : ℕ} {F G : Set Word} {x y z : Word}

variable {A B C : Clause ℕ} {φ ψ ρ : Formula} {a b' : Term}

open UniformDiagonalization

namespace Width

variable {f : Word → Bool} {u v w : Term} {s t : Formula}

theorem coded (k : ℕ) : ComputableInPolyTime (fun φ => encCNF (raised k φ)) encCNF encBits :=
  (raised_poly k).encoding_comp

theorem lower (hg : YonedaAI.UniformGoal) (hp : F ∈ P encBits) (k : ℕ) :
    ∃ φ : Formula, φ.IsExactThreeDistinct ∧ ¬Right F (encCNF (raised k φ)) := by
  by_contra! he
  obtain ⟨f,hf,hf'⟩ := hp
  have ha : EUThreeSAT ∈ P encCNF := by
    refine ⟨_,EUThreeSAT.computableInPolyTime_syntaxCheck.bool_and' (hf.comp (coded k)),?_⟩
    intro φ
    rw [Bool.and_eq_true_iff,EUThreeSAT.syntaxCheck_iff,Function.comp_apply,← hf']
    change φ.IsExactThreeDistinct ∧ φ.Satisfiable ↔ _
    apply and_congr_right
    intro h
    unfold Right at he
    rw [he φ h,sat_language]
    change _ ↔ cnfDecoder.decode _ ∈ SAT
    rw [cnfDecoder.decode_enc,mem_SAT,raised_sat]
  exact hg (EUThreeSAT_npComplete.P_eq_NP_of_mem_P ha encBits)

theorem breach (hg : YonedaAI.UniformGoal) (hp : F ∈ P encBits)
    (hc : Calibrated F) (k : ℕ) :
    ∃ n > k, ∃ x y z, Breach F n x y z ∧ ¬Right F x := by
  obtain ⟨φ,hφ,he⟩ := lower hg hp k
  obtain ⟨n,hn,x,y,z,hb,hr,_⟩ := regular_error hφ k hc he
  exact ⟨n,hn,x,y,z,hb,hr⟩

theorem calibrated_iff : YonedaAI.UniformGoal ↔
    ∀ i, Calibrated (Uniform.Search.base i) → ∀ k, ∃ n > k, ∃ x y z : Word,
      Step n x y z ∧ Adjacent (delta n) x y z ∧
      conflict x y z (pIndexed (i,x)) (pIndexed (i,y)) (pIndexed (i,z)) = true := by
  constructor
  · intro hg i hi k
    obtain ⟨n,hn,x,y,z,hb,_⟩ := breach hg (Uniform.Search.base_poly i) hi k
    exact ⟨n,hn,x,y,z,hb.1,hb.1.adjacent,hb.executable⟩
  intro h
  rw [uniform_sat]
  intro hp
  obtain ⟨i,he⟩ := Uniform.Search.exhaustive hp
  have hc : Calibrated (Uniform.Search.base i) := by rw [he]; exact fun _ _ => Iff.rfl
  obtain ⟨n,hn,x,y,z,_,_,hh⟩ := h i hc 0
  have hf : Fails (Uniform.Search.base i) x y z :=
    (conflict_iff (fun w => pIndexed (i,w)) _ _ _).mp hh
  rw [he] at hf
  exact detects.mp hf.detect (correct x)

theorem exact_iff : YonedaAI.UniformGoal ↔
    ∀ i k, ∃ n > k, ∃ x y z : Word,
      Breach (hybrid (Uniform.Search.base i)) n x y z := by
  constructor
  · intro hg i k
    obtain ⟨n,hn,x,y,z,hb,_⟩ := breach hg (hybrid_poly (Uniform.Search.base_poly i))
      (hybrid_calibrated _) k
    exact ⟨n,hn,x,y,z,hb⟩
  intro h
  rw [uniform_sat]
  intro hp
  obtain ⟨i,he⟩ := Uniform.Search.exhaustive hp
  have hu : hybrid (Uniform.Search.base i) = sat.language := by
    rw [he]
    ext x
    by_cases hx : Binary x
    · exact hybrid_calibrated _ _ hx
    exact hybrid_outside hx
  obtain ⟨n,_,x,y,z,hb⟩ := h i 0
  rw [hu] at hb
  exact hb.2 hb.1.genuine.1.correct


end Width

end QGCT.Consistency
