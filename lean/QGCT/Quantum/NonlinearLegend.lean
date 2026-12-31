module

public import QGCT.Quantum.NonlinearProfiles

/-!
# One simultaneous code for every attached signal
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Nonlinear

open QGCT.Quantum.Echo

variable {I : Type} {P Q R : (I → Bool) → Bool}
    {x y z : I → Bool} {b c : Bool}

open scoped Classical

variable [Fintype I]

def encode (P : (I → Bool) → Bool) (b : Bool) : Values P b ↪ Fin 4 :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin]
    exact profile_small _ _))

def code (P : (I → Bool) → Bool) (b : Bool) (x : I → Bool) :=
  encode P b ⟨profile P b x,x,rfl⟩

lemma code_iff : code P b x = code P b y ↔ ∀ Q : Profile P b, Q.val x = Q.val y := by
  unfold code
  rw [(encode P b).injective.eq_iff,Subtype.ext_iff]
  exact funext_iff

abbrev Symbol := Bool × Fin 4 × Fin 4

def legend (P : (I → Bool) → Bool) (x : I → Bool) : Symbol :=
  (P x,code P false x,code P true x)

lemma legend_self (h : legend P x = legend P y) : P x = P y :=
  congrArg Prod.fst h

lemma legend_code (h : legend P x = legend P y) (b : Bool) : code P b x = code P b y := by
  cases b
  · exact congrArg Prod.fst (congrArg Prod.snd h)
  exact congrArg Prod.snd (congrArg Prod.snd h)

/-- The root code determines the value at every attached site. -/
lemma Tied.read (h : Tied P Q) (e : legend P x = legend P y) : Q x = Q y := by
  rcases h with h|⟨a,b,u,v⟩
  · exact h x y (legend_self e)
  exact (code_iff.mp (legend_code e b)) ⟨Q,a,u,v⟩


end QGCT.Quantum.Nonlinear
