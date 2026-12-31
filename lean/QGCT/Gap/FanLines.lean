module

public import QGCT.Gap.FanBands

/-!
# Every disjoint block witnesses two descents

A block contains one distinguished bit and two others. Switch
them on in this order inside a zero input. The output alternates
at every step. The fan price thus charges 3m−1 at budget m.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Fan

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {m : ℕ}

def unit (i : Fin m) (t : Bool) : BitString m := fun j => t && decide (j = i)

def block (i : Fin m) (a b : Bool) : Input m :=
  Fin.append (unit i true) (Fin.append (unit i a) (unit i b))

def origin (m : ℕ) : Input m := fun _ => false

theorem unit_weight (i : Fin m) (a : Bool) : BitString.weight (unit i a) = a.toNat := by
  cases a <;> simp [BitString.weight,unit]
  rw [show (univ.filter (fun j => j = i)) = {i} by ext; simp]
  simp

theorem block_weight (i : Fin m) (a b : Bool) :
    BitString.weight (block i a b) = 1 + (a.toNat+b.toNat) := by
  simp only [block,BitString.weight_eq_sum_toNat,Fin.sum_univ_add,Fin.append_left,Fin.append_right]
  simp only [← BitString.weight_eq_sum_toNat,unit_weight,Bool.toNat_true]

theorem block_tail (i : Fin m) (a b : Bool) :
    BitString.weight (tail (block i a b)) = a.toNat+b.toNat := by
  have hh : front (block i a b) = unit i true := funext fun j => Fin.append_left _ _ j
  have hw := weight_split (block i a b)
  rw [hh,unit_weight,block_weight,Bool.toNat_true] at hw
  omega

theorem block_le (i : Fin m) {a b a' b' : Bool} (ha : a ≤ a') (hb : b ≤ b') :
    block i a b ≤ block i a' b' := by
  intro j
  cases j using Fin.addCases with
  | left j => simp [block]
  | right j =>
    cases j using Fin.addCases with
    | left j =>
      simp only [block,Fin.append_right,Fin.append_left,unit,Bool.le_iff_imp,Bool.and_eq_true]
      exact And.imp (Bool.le_iff_imp.mp ha) id
    | right j =>
      simp only [block,Fin.append_right,unit,Bool.le_iff_imp,Bool.and_eq_true]
      exact And.imp (Bool.le_iff_imp.mp hb) id

theorem block_disjoint {i j : Fin m} (h : i ≠ j) :
    block i true true ≤ mirror (block j true true) := by
  intro k
  cases k using Fin.addCases with
  | left k =>
    simp only [block,mirror,unit,Fin.append_left,Bool.le_iff_imp]
    simp
    exact fun hi hj => h (hi.symm.trans hj)
  | right k =>
    cases k using Fin.addCases <;>
      simp only [block,mirror,unit,Fin.append_left,Fin.append_right,Bool.le_iff_imp] <;>
      simp <;> exact fun hi hj => h (hi.symm.trans hj)

def line (i : Fin m) : Path (m+(m+m)) where
  a := origin m
  b := block i false false
  c := block i true false
  d := block i true true
  ab _ := Bool.false_le _
  bc := block_le _ (by decide) le_rfl
  cd := block_le _ le_rfl (by decide)

def lines (m : ℕ) : Family (m+(m+m)) m where
  path := line
  disjoint _ _ h := block_disjoint h

variable (hm : 3 ≤ m)

theorem alternates (i : Fin m) :
    target hm (line i).a = true ∧ target hm (line i).b = false ∧
    target hm (line i).c = true ∧ target hm (line i).d = false := by
  have h₀ : small (origin m) := by simp [small,origin,BitString.weight]
  have h₁ : small (block i false false) := by simp [small,block_weight]
  have h₂ : small (block i true false) := by simp [small,block_weight]
  have hf : BitString.weight (block i true true) = 3 := by rw [block_weight]; rfl
  have hh := weight_total (block i true true)
  have h₃ : ¬ small (block i true true) := by unfold small; omega
  have h₄ : ¬ small (mirror (block i true true)) := by unfold small; omega
  simp only [line,target_low hm h₀,target_low hm h₁,target_low hm h₂,target_mid hm h₃ h₄]
  have hz : BitString.weight (origin m) = 0 := by simp [origin,BitString.weight]
  rw [middle,ite_eq_left (by omega)]
  simp [rest,active,hz,block_tail,block_weight]

theorem active_target : ¬ initial {target hm} := by
  let i : Fin m := ⟨0,by omega⟩
  intro hh
  have hu := hh.2 _ (Set.mem_singleton _) (line i).ab
  obtain ⟨ha,hb,_⟩ := alternates hm i
  exact Bool.false_ne_true (hb.symm.trans (Bool.le_iff_imp.mp hu ha))

theorem line_full (i : Fin m) : charge (line i) {target hm} = 2 := by
  obtain ⟨ha,hb,hc,hd⟩ := alternates hm i
  have h₁ : ¬ precedes {target hm} (line i).a (line i).b :=
    fun h => Bool.false_ne_true (hb.symm.trans (h _ (Set.mem_singleton _) ha))
  have h₂ : ¬ precedes {target hm} (line i).c (line i).d :=
    fun h => Bool.false_ne_true (hd.symm.trans (h _ (Set.mem_singleton _) hc))
  simp only [charge,Path.rows,drops_cons,h₁,h₂,ite_false,drops_one]
  omega

theorem price_exact :
    ((lines m).price (by omega)).value {target hm} + 1 = 3*m := by
  simp only [Family.price,Family.mass,lines,line_full,activation,active_target,ite_false,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  omega

end QGCT.Gap.Slices.Fan
