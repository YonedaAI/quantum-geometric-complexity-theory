module

public import QGCT.Quantum.SatWeaveGuard

/-!
# Simultaneously packing table and block inputs
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatWeave

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL
open QGCT.BooleanSemantics
open QGCT.Quantum.SatFlow

open scoped Classical

variable {b c d a z p m n L k : ℕ}

structure Schema where
  b : ℕ
  d : ℕ
  a : ℕ
  z : ℕ
  c : ℕ
  p : ℕ
  split : Layout b d a z c

namespace Schema

variable (S : Schema)

abbrev Block := Fin S.b
abbrev Slot := Fin S.p
abbrev Word := BitString S.c
abbrev Low := BitString S.d
abbrev Left := BitString S.a
abbrev Right := BitString S.z

abbrev Fixed := (S.Block × Fin (S.p+1)) ⊕ S.Left ⊕ S.Right
abbrev Name := S.Fixed ⊕ (Bool × S.Word)
abbrev Source := S.Block → S.Slot → S.Word
abbrev Table := S.Left → S.Right → S.Word

def acc (j : S.Block) (t : Fin (S.p+1)) : S.Name := .inl (.inl (j,t))
def left (u : S.Left) : S.Name := .inl (.inr (.inl u))
def right (v : S.Right) : S.Name := .inl (.inr (.inr v))
def check (w : S.Word) : S.Name := .inr (false,w)
def fetch (w : S.Word) : S.Name := .inr (true,w)

def finalBit (j : S.Block) := S.acc j (Fin.last S.p)

def foldValue (Q : S.Source) : BitString S.b :=
  fun j => parity S.p (fun t => parity S.c (Q j t))

def answer (Q : S.Source) (W : S.Table) :=
  let y := S.foldValue Q
  W (y ∘ S.split.left) (y ∘ S.split.right) (S.split.value (y ∘ S.split.low))

def step (Q : S.Source) (j : S.Block) (t : S.Slot) (r s : Bool) :=
  xorStep (S.acc j t.castSucc) (S.check (Q j t)) (S.acc j t.succ) r s

def demand (W : S.Table) (u : S.Left) (v : S.Right) :=
  force (S.left u) (S.right v) (S.fetch (W u v))

def static : CNF S.Name :=
  univ.toList.map (fun w => [(S.check w,parity S.c w)]) ++
  univ.toList.map (fun j => [(S.acc j 0,false)]) ++
  univ.toList.map (fun u => imply (S.finalBit ∘ S.split.left) u (S.left u) true) ++
  univ.toList.map (fun v => imply (S.finalBit ∘ S.split.right) v (S.right v) true) ++
  univ.toList.map (fun z : S.Word × S.Low =>
    imply (S.finalBit ∘ S.split.low) z.2 (S.fetch z.1) (z.1 (S.split.value z.2)))

def steps (Q : S.Source) : CNF S.Name :=
  univ.toList.map (fun z : S.Block × S.Slot × Bool × Bool =>
    S.step Q z.1 z.2.1 z.2.2.1 z.2.2.2)

def demands (W : S.Table) : CNF S.Name :=
  univ.toList.map (fun z : S.Left × S.Right => S.demand W z.1 z.2)

/-- Every variable-width clause is static. The varying clauses use
one packed source or table word per occurrence in a ternary clause. -/
def clauses (Q : S.Source) (W : S.Table) := S.static ++ S.steps Q ++ S.demands W

def Compatible (Q : S.Source) (W : S.Table) (σ : S.Name → Bool) : Prop :=
  (∀ w, σ (S.check w) = parity S.c w) ∧
  (∀ j, σ (S.acc j 0) = false) ∧
  (∀ u, (σ ∘ S.finalBit) ∘ S.split.left = u → σ (S.left u) = true) ∧
  (∀ v, (σ ∘ S.finalBit) ∘ S.split.right = v → σ (S.right v) = true) ∧
  (∀ w l, (σ ∘ S.finalBit) ∘ S.split.low = l → σ (S.fetch w) = w (S.split.value l)) ∧
  (∀ j t, σ (S.acc j t.succ) = (σ (S.acc j t.castSucc) ^^ σ (S.check (Q j t)))) ∧
  (∀ u v, σ (S.left u) = true → σ (S.right v) = true → σ (S.fetch (W u v)) = true)

theorem clauses_eval (Q : S.Source) (W : S.Table) (σ : S.Name → Bool) :
    (S.clauses Q W).eval σ = true ↔ S.Compatible Q W σ := by
  simp only [clauses,static,steps,demands,CNF.eval_append,Bool.and_eq_true,
    CNF.eval_map_eq_true_iff,mem_toList,mem_univ,true_implies,Prod.forall,step,demand,
    xorStep_eval,imply_eval,force_eval,Compatible,and_assoc]
  simp [Clause.eval_cons,Literal.eval_mk,Function.comp_assoc]

end Schema

end QGCT.Quantum.SatWeave
