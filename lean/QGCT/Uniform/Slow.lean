module

public import QGCT.Uniform.Immunity
import CslibFrontier.Computability.Complexity.Classes.EXP.Padding
import CslibFrontier.Tactic.PolyTime

/-!
# An almost-everywhere time lower bound on every sound evaluator

The machine may be partial. Its output on halting need only separate
the fixed and moved inputs by equality to a polynomial-time word.
This includes producing the permutation itself, or deciding support.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Complexity Cslib.Encoding Filter
open Turing Turing.MultiTapeTM Cslib.Complexity.Ladner Cslib.Complexity.RecursiveCore
open scoped Classical

namespace QGCT.Uniform.Level

namespace Cost

open Turing.MultiTapeTM.Universal

variable {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State)
    {p : Word → ℕ} {f : Word → Word}

def stopped (p : Word → ℕ) :=
  {x | (tm.runFrom (tm.initCfg x) (2 ^ p x)).Halted}

def reportsFixed (p : Word → ℕ) (f : Word → Word) :=
  {x ∈ stopped tm p | (tm.runFrom (tm.initCfg x) (2 ^ p x)).output = f x}

def Sound (U : Detector) (f : Word → Word) :=
  ∀ x : Word, ∀ t : ℕ, (tm.runFrom (tm.initCfg x) t).Halted →
    ((tm.runFrom (tm.initCfg x) t).output = f x ↔ swap U.pair x = x)

variable [Finite State]

theorem outcomes (hp : ComputableInPolyTime p encBits encUnary)
    (hf : ComputableInPolyTime f encBits encBits) :
    stopped tm p ∈ EXP encBits ∧ reportsFixed tm p f ∈ EXP encBits := by
  have := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  obtain ⟨i,_,hi⟩ := exists_index_ge (desc eS eBit tm) 0
  have h₁ : ComputableInPolyTime (fun u : Word × ℕ => (runIndexed i u.1 u.2).2)
      (encProd encBits encUnary) encBool := by fun_prop
  have h₂ : ComputableInPolyTime
      (fun u : Word × ℕ => decide (runIndexed i u.1 u.2 = ((f u.1).map eBit,true)))
      (encProd encBits encUnary) encBool := by fun_prop
  constructor
  · convert setOf_mem_EXP_of_computableInPolyTime_pad h₁ hp using 1
    ext x
    simp [stopped,runIndexed,hi,universal_desc,Cfg.Halted]
  convert setOf_mem_EXP_of_computableInPolyTime_pad h₂ hp using 1
  ext x
  simp only [reportsFixed,stopped,Set.mem_ofPred_eq,runIndexed,hi,universal_desc,decide_eq_true_eq,
    Prod.mk.injEq,(List.map_injective_iff.mpr eBit.injective).eq_iff,Cfg.Halted,
    Option.isNone_iff_eq_none,and_comm]

omit [Finite State] in
theorem stopped_iff (x : Word) (p : Word → ℕ) :
    x ∈ stopped tm p ↔ ∃ t ≤ 2^p x, (tm.runFrom (tm.initCfg x) t).Halted := by
  refine ⟨fun h => ⟨_,le_rfl,h⟩,?_⟩
  rintro ⟨t,ht,hh⟩
  change (tm.runFrom _ _).Halted
  rwa [runFrom_eq_of_halt _ _ ht hh]

variable {tm} {U : Detector}

theorem Sound.covered (hs : Sound tm U f) (hf : ComputableInPolyTime f encBits encBits)
    (hp : ComputableInPolyTime p encBits encUnary) :
    Covered (stopped tm p) := by
  obtain ⟨ht,he⟩ := outcomes tm hp hf
  have h := (U.partial_decision he (exp_inter ht (compl_mem_EXP he))
    (fun x hx => (hs x _ hx.1).mp hx.2)
    (fun x hx h => hx.2 ⟨hx.1,(hs x _ hx.1).mpr h⟩)).2
  have hu : reportsFixed tm p f ∪ stopped tm p ∩ (reportsFixed tm p f)ᶜ = stopped tm p := by
    ext x
    simp only [Set.mem_union,Set.mem_inter_iff,Set.mem_compl_iff,reportsFixed,Set.mem_ofPred_eq]
    tauto
  rwa [hu] at h

theorem Sound.slow (hs : Sound tm U f) (hf : ComputableInPolyTime f encBits encBits)
    (c d : ℕ) :
    (∃ b, Width (stopped tm (fun x => c*(x.length+1)^d)) b) ∧
    (∀ᶠ n in atTop, ∀ b : Bool, ∀ t ≤ 2^(c*(n+2)^d),
      ¬(tm.runFrom (tm.initCfg (U.pair (n,b))) t).Halted) := by
  let p := fun x : Word => c*(x.length+1)^d
  have hc := hs.covered hf (p := p) (by unfold p; fun_prop)
  refine ⟨hc.width,?_⟩
  filter_upwards [U.avoids hc] with n hn
  intro b t ht hh
  exact hn b ((stopped_iff _ _ _).mpr ⟨t,by unfold p; rw [U.preserves n b]; exact ht,hh⟩)

end Cost
end QGCT.Uniform.Level
