module

public import QGCT.First.Codes

/-!
# Bit costs of productive transitions including unfinished frames
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.First

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Complexity.UniformDiagonalization
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open QGCT.Prefix

abbrev Bits := List Bool
abbrev Entry := Key × Act

def Live (a : Act) := a.state ≠ none ∨ a.output ≠ none
def moveFee (a : Act) := if a.inputTape = .pos then 2 else 0
def keyFee (k : Key) : ℕ := match k.input with
  | none => if k.work = [] then 0 else 6
  | some n => 6 + 4*n
def fee (r : Entry) : ℕ :=
  if Live r.2 then 5 + keyFee r.1 + moveFee r.2 else 0

theorem head_cost (w : Bits) (h : dropDelimited w ≠ []) :
    2*(undelimit w).length + 1 + (dropDelimited w).length ≤ w.length := by
  induction w using List.twoStepInduction with
  | nil => contradiction
  | singleton b => cases b <;> contradiction
  | cons_cons b x tail ih _ =>
    cases b
    · simp [undelimit,dropDelimited]; omega
    simp only [undelimit,dropDelimited,List.length_cons] at *
    specialize ih h
    omega

theorem rest_cost (w : Bits) (h : 0 < (dropDelimited w).length) :
    2*(undelimit w).length + 1 + (dropDelimited w).length ≤ w.length :=
  head_cost w (List.length_pos_iff.mp h)

theorem sym_size {w : Bits} {n : ℕ} (h : symDecoder.decode w = some n) :
    w.length = n+1 := by
  cases w with
  | nil => contradiction
  | cons b w =>
    change some w.length = some n at h
    rw [List.length_cons,Option.some.inj h]

theorem key_size (w : Bits) : keyFee (keyDecoder.decode w) ≤ 2*w.length := by
  change (match symDecoder.decode (undelimit (dropDelimited w)) with
    | none => if (frames (dropDelimited (dropDelimited w))).map symDecoder.decode = []
                then 0 else 6
    | some n => 6 + 4*n) ≤ _
  split
  · split
    · omega
    next h =>
      have hn : dropDelimited (dropDelimited w) ≠ [] := by
        intro he
        simp [he] at h
      have h1 := head_cost _ hn
      have h2 := List.length_pos_iff.mpr hn
      have h3 := rest_cost w (by omega)
      omega
  next n h =>
    change 6 + 4*n ≤ 2*w.length
    have h1 := sym_size h
    have h2 := length_undelimit_add_dropDelimited_le (dropDelimited w)
    have h3 := rest_cost w (by omega)
    omega

theorem act_size (w : Bits) (h : Live (actDecoder.decode w)) :
    4 + moveFee (actDecoder.decode w) ≤ w.length := by
  let v := dropDelimited (dropDelimited w)
  have hv : 2 ≤ v.length := by
    change symDecoder.decode (dropDelimited v) ≠ none ∨
      symDecoder.decode (undelimit v) ≠ none at h
    rcases h with h|h
    · obtain ⟨n,hn⟩ := Option.ne_none_iff_exists'.mp h
      have h1 := sym_size hn
      have h2 := rest_cost v (by omega)
      omega
    obtain ⟨n,hn⟩ := Option.ne_none_iff_exists'.mp h
    have h1 := sym_size hn
    have h2 := length_undelimit_add_dropDelimited_le v
    omega
  unfold v at hv
  have h2 := rest_cost (dropDelimited w) (by omega)
  have h1 := rest_cost w (by omega)
  unfold moveFee
  split
  · next h =>
      have hn : undelimit w ≠ [] := by
        change signDecoder.decode (undelimit w) = .pos at h
        intro he
        rw [he] at h
        contradiction
      have := List.length_pos_iff.mpr hn
      omega
  omega

theorem row_size (w : Bits) : fee (row w) ≤ w.length := by
  change fee (keyDecoder.decode (undelimit w),actDecoder.decode (dropDelimited w)) ≤ _
  unfold fee
  split
  · next h =>
      have hk := key_size (undelimit w)
      have ha := act_size (dropDelimited w) h
      have hw := rest_cost w (by omega)
      dsimp only
      omega
  omega
end QGCT.First
