module

public import QGCT.Catalog.SATReach
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Map

/-!
# Finite syntax for arbitrary CSLib sequential machines

A program names its start state and tabulates one action per possible
combination of the state, input symbol and work-head symbols. The
description is independent of running time and input length. Renaming
finite states preserves the halting output on every word.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open _root_.Turing Finset

variable {k h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {R : Finset (Name d)}

namespace Census

open Paired

variable {q : ℕ}

abbrev Key (k q : ℕ) := Fin q × Option Bool × (Fin k → Option Bool)
abbrev Value (k q : ℕ) := SignType × (Fin k → Option (Option Bool) × SignType) ×
  Option Bool × Option (Fin q)
abbrev Program (k q : ℕ) := Fin q × (Key k q → Value k q)

def encode (M : MultiTapeTM k Bool (Fin q)) : Program k q :=
  (M.q₀,fun x =>
    let a := M.tr x.1 x.2.1 x.2.2
    (a.inputTape,a.workTapes,a.output,a.state))

theorem encode_inj : Function.Injective (@encode k q) := by
  intro A B h
  obtain ⟨h₀,h₁⟩ := Prod.mk.inj h
  have ht : A.Tr = B.Tr := by
    funext z x w a
    apply propext
    rw [tr_iff,tr_iff]
    have ha : A.tr z x w = B.tr z x w := by
      have hf := congrFun h₁ (z,x,w)
      let val : Value k q → Action k Bool (Fin q) :=
        fun a => ⟨a.1,a.2.1,a.2.2.1,a.2.2.2⟩
      exact congrArg val hf
    rw [ha]
  rcases A with ⟨⟨s,f⟩,hs⟩
  rcases B with ⟨⟨s',f'⟩,hs'⟩
  change s = s' at h₀
  change f = f' at ht
  subst s' f'
  rfl

theorem rename (e : Q ↪ Fin q) {x y : List Bool}
    (H : M.Computes x y) :
    (M.map e (Function.Embedding.refl Bool)).Computes x y := by
  let i := Function.Embedding.refl Bool
  obtain ⟨u,hu,ho⟩ := H
  suffices (M.map e i).Computes (x.map i) (y.map i) by
    have hid (l : List Bool) : l.map i = l := List.map_id _
    rw [hid,hid] at this
    exact this
  refine ⟨u,?_⟩
  have he : (M.map e i).initCfg (x.map i) = (M.initCfg x).map e i :=
    (Cfg.map_init e i M.q₀).symm
  rw [he,runFrom_map_map]
  change (M.runFrom (M.initCfg x) u).state = none at hu
  simp only [Cfg.Halted,Cfg.map_state,Cfg.map_output,hu,ho,Option.map_none,and_self]

theorem alphabet_size :
    Fintype.card (Key k q) = 3*q*3^k ∧ Fintype.card (Value k q) = 9*(q+1)*12^k := by
  have h : Fintype.card SignType = 3 := by decide
  simp only [Key,Value,Fintype.card_prod,Fintype.card_option,Fintype.card_fin,
    Fintype.card_bool,Fintype.card_fun,h]
  constructor <;> ring

theorem program_card (k q : ℕ) :
    Fintype.card (Program k q) = q * (9*(q+1)*12^k)^(3*q*3^k) := by
  simp only [Program,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,
    (alphabet_size (k := k) (q := q)).1,(alphabet_size (k := k) (q := q)).2]

end Census

end QGCT.Catalog.Split
