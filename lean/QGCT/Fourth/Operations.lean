module

public import QGCT.Transit.Cost

/-!
# Separate bit costs of marking, moving left and moving right
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Fourth

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Complexity.UniformDiagonalization
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open QGCT.Prefix QGCT.First
open QGCT.Transit (Edit Forbidden marks bans prevents limited)
variable {d : Desc} {r : Entry} {i n t : ℕ}

def rate : Forbidden → ℕ
  | .mark => 4
  | _ => 2

def edit (u : Forbidden) (a : Edit) := if bans u a then 0 else rate u
def debit (a : Edit) := edit .mark a + edit .left a + edit .right a
def spend (u : Forbidden) (a : Act) := (a.workTapes.map (edit u)).sum
def total (a : Act) := (a.workTapes.map debit).sum

theorem decompose (a : Act) :
    total a = spend .mark a + spend .left a + spend .right a := by
  unfold total debit spend
  rw [List.sum_map_add,List.sum_map_add]

theorem shift_cost (w : Bits) :
    edit .left (tapeActDecoder.decode w) + edit .right (tapeActDecoder.decode w) ≤
      (if dropDelimited w = [] then 0 else 2) := by
  have hs : (tapeActDecoder.decode w).2 = signDecoder.decode (dropDelimited w) := rfl
  simp only [edit,bans,rate,hs]
  cases h : dropDelimited w with
  | nil => simp [signDecoder,signOf]
  | cons b w =>
    cases b <;> simp [signDecoder,signOf]

theorem mark_cost (w : Bits) :
    edit .mark (tapeActDecoder.decode w) ≤ 2*(undelimit w).length := by
  rw [edit]
  split
  · omega
  next h =>
    obtain ⟨a,he⟩ := not_not.mp (show ¬¬marks (tapeActDecoder.decode w) from h)
    change (Decoder.option symDecoder).decode (undelimit w) = some (some a) at he
    cases h : undelimit w with
    | nil => rw [h] at he; contradiction
    | cons b w =>
      rw [h] at he
      have ht := sym_size (w:=w) (n:=a) (Option.some.inj he)
      rw [rate,List.length_cons]
      omega

theorem debit_cost (w : Bits) : debit (tapeActDecoder.decode w) ≤ w.length := by
  have hz := length_undelimit_add_dropDelimited_le w
  have hm := mark_cost w
  have hs := shift_cost w
  rw [debit]
  split at hs
  · omega
  next h =>
    have := head_cost _ h
    have := List.length_pos_iff.mpr h
    omega

theorem inside (w : Bits) :
    2*((frames w).map (debit ∘ tapeActDecoder.decode)).sum ≤ w.length := by
  exact (Nat.mul_le_mul_left 2 (List.sum_le_sum
    (f:=debit ∘ tapeActDecoder.decode) (g:=List.length)
    (fun v _ => debit_cost v))).trans (sizes w)

theorem inside_total (w : Bits) :
    2*total (actDecoder.decode w) ≤ (undelimit (dropDelimited w)).length := by
  unfold total
  change 2*((((frames _).map tapeActDecoder.decode)).map debit).sum ≤ _
  rw [List.map_map]
  exact inside _

theorem charge (u : Forbidden) (hd : ¬ limited d) :
    rate u ≤ ∑ r ∈ d.table.toFinset, spend u r.2 := by
  have hn : ¬prevents d u := fun h => hd (.inr ⟨u,h⟩)
  unfold prevents at hn
  push Not at hn
  obtain ⟨r,hr,e,he,hu⟩ := hn
  have hb : rate u ∈ r.2.workTapes.map (edit u) := List.mem_map.mpr
    ⟨e,he,by rw [edit,ite_eq_right hu]⟩
  exact (List.le_sum_of_mem hb).trans (Finset.single_le_sum
    (f:=fun r : Entry => spend u r.2) (fun _ _ => Nat.zero_le _) (List.mem_toFinset.mpr hr))

theorem all_ops (hd : ¬ limited d) : 8 ≤ ∑ r ∈ d.table.toFinset, total r.2 := by
  simp only [decompose,sum_add_distrib]
  exact Nat.add_le_add (Nat.add_le_add (charge .mark hd) (charge .left hd)) (charge .right hd)
end QGCT.Fourth
