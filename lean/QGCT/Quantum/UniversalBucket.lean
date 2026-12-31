module

public import QGCT.Quantum.UniversalFamily

/-!
# Realizing sparse parity maps by a linear number of actual gates
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Universal

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

open scoped Classical

variable {n m k l d s : ℕ}
    {p : Program signature n k} {q : Program signature n l}
    {r : Program signature n m}
    {X Y Z : Type}

variable {F : X → Signal n} {G : Y → Signal n} {H : Z → Signal n}
    {a b : Signal n} {x y : BitString n}

variable [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {f : Stubs X → Y}

def diff (F : X → Signal n) (x y : BitString n) :=
  univ.filter fun i => F i x ≠ F i y

def inputs (f : Stubs X → Y) (j : Y) := univ.filter fun i => f i = j

def project (f : Stubs X → Y) (F : X → Signal n) (j : Y) :=
  parity (F ∘ Prod.fst) (inputs f j)

omit [DecidableEq X] in
lemma cost_project (f : Stubs X → Y) :
    (∑ j, (4*(inputs f j).card+1)) = 32*Fintype.card X + Fintype.card Y := by
  have h : ∑ j, (inputs f j).card = 8*Fintype.card X := by
    simpa [inputs,Stubs,Fintype.card_prod,mul_comm] using sum_fiberwise univ f (fun _ => (1:ℕ))
  rw [sum_add_distrib,← mul_sum,h,sum_const,card_univ,smul_eq_mul]
  ring

lemma build_project (f : Stubs X → Y) (F : X → Signal n)
    (hn : Fintype.card X = 2*Fintype.card Y) :
    Build F (project f F) (33*Fintype.card X) := by
  suffices h : Build F (project f F) (∑ j, (4*(inputs f j).card+1)) from
    h.mono (by rw [cost_project];omega)
  apply build_all
  intro j k p hp
  exact parity_build (F:=F ∘ Prod.fst) (fun i => hp i.1) _

omit [DecidableEq X] in
lemma Expands.detect (h : Expands f) (F : X → Signal n) (x y : BitString n)
    (hs : 0 < (diff F x y).card) (hd : 2000*(diff F x y).card ≤ Fintype.card X) :
    (diff F x y).card ≤ (diff (project f F) x y).card := by
  apply (h.many _ hs hd).trans
  apply card_le_card
  intro j hj
  have e : ((inputs f j).filter fun i => F i.1 x ≠ F i.1 y) =
      (incident (diff F x y)).filter fun i => f i = j := by
    ext t
    simp [inputs,incident,diff,and_comm]
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  apply parity_one
  exact (congrArg card e).trans (mem_filter.mp hj).2


end QGCT.Quantum.Universal
