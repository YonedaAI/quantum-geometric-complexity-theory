module

public import QGCT.Cuts.Seeds
public import QGCT.Cuts.Ground

/-!
# Two seed functions followed by three legal gates
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Cuts

open Locality

variable {n k : ℕ} {R A H U B M D : Finset (BitString n)} {x : BitString n}

def start (H : Finset (BitString n)) (b g : BooleanFunction n) :=
  insert g (insert b (ground H))

def finish (H : Finset (BitString n)) (b g : BooleanFunction n) : Pool n :=
  insert (fun y => b y && !g y) (insert (fun y => !g y)
    (insert (fun y => b y && g y) (start H b g)))

def change (r : Row n) (H : Finset (BitString n)) (b g : BooleanFunction n) :=
  r.value (finish H b g) - r.value (start H b g)

theorem change_pos (r : Row n) (H : Finset (BitString n)) (b g : BooleanFunction n) :
    0 ≤ change r H b g :=
  sub_nonneg.mpr (r.mono fun _ hf =>
    Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hf)))

theorem gate_budget {I : Type*} [Fintype I] (p : Model n I)
    (H : Finset (BitString n)) (b g : BooleanFunction n) :
    ∑ i, change (p.row i) H b g ≤ 3 := by
  let S := start H b g
  let T := insert (fun y => b y && g y) S
  let V := insert (fun y => !g y) T
  let P := p.fee univ
  have hb : b ∈ S := Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have hg : g ∈ S := Set.mem_insert _ _
  have h₁ : P.value T ≤ P.value S + 1 :=
    P.step S .and (fun i => if i.val = 0 then b else g) (fun i => by split <;> assumption)
  have h₂ : P.value V ≤ P.value T + 1 :=
    P.step T .not (fun _ => g) (fun _ => Set.mem_insert_of_mem _ hg)
  have h₃ : P.value (finish H b g) ≤ P.value V + 1 := by
    have hc : b ∈ V := Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hb)
    have hd : (fun y => !g y) ∈ V := Set.mem_insert _ _
    exact P.step V .and (fun i => if i.val = 0 then b else (fun y => !g y))
      (fun i => by split <;> assumption)
  simp only [change,sum_sub_distrib]
  change P.value (finish H b g) - P.value S ≤ 3
  linarith

def amount (r : Row n) (H B : Finset (BitString n)) :=
  r.value (insert (flag B) (ground H))

theorem initial_zero (r : Row n) (hr : r.points ⊆ R)
    {b g q : BooleanFunction n} (hb : Match R b (flag B))
    (hg : Match R g q) (hq : q ∈ inputs n) :
    r.value (start H b g) = amount r H B := by
  have hh : q ∈ insert b (ground H) := Set.mem_insert_of_mem _ (free _ hq)
  rw [start,insert_free r g q hh (fun y hy => hg y (hr hy))]
  exact r.agree _ (fun y hy => hb y (hr hy))

end QGCT.Cuts
