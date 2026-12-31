module

public import QGCT.Fourth.Operations

/-!
# Sharpened lower bounds on the encoded keys and actions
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

def quiet (k : Key) := k.state = 0 ∧ k.work = List.replicate k.work.length none

def price (k : Key) : ℕ :=
  if k.work = [] then 0 else
  match k.input with
  | none => if quiet k then 6 else 8
  | some n => 10+4*n

theorem cheap (w : Bits) (h : (keyDecoder.decode w).work ≠ []) :
    6 ≤ 2*w.length ∧ (2*w.length < 8 → quiet (keyDecoder.decode w)) := by
  have hn : dropDelimited (dropDelimited w) ≠ [] := by
    change (frames (dropDelimited (dropDelimited w))).map symDecoder.decode ≠ [] at h
    intro he
    simp [he] at h
  have h1 := List.length_pos_iff.mpr hn
  have h2 := rest_cost _ h1
  have h3 := rest_cost w (by omega)
  refine ⟨by omega,fun hw => ?_⟩
  refine ⟨show (undelimit w).length = 0 from by omega,?_⟩
  let b := dropDelimited (dropDelimited w)
  have hb : b.length = 1 := by unfold b;omega
  change (frames b).map symDecoder.decode =
    List.replicate ((frames b).map symDecoder.decode).length none
  obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp hb
  rw [ha]
  cases a <;> simp only [frames_cons,undelimit,dropDelimited,frames_nil,
    List.map_cons,List.map_nil] <;> rfl

theorem key (w : Bits) : price (keyDecoder.decode w) ≤ 2*w.length := by
  rw [price]
  split
  · omega
  next h =>
    split
    · obtain ⟨h₀,h₁⟩ := cheap w h
      split
      · exact h₀
      next hn => exact le_of_not_gt (mt h₁ hn)
    next n he =>
      change symDecoder.decode (undelimit (dropDelimited w)) = some n at he
      have hn : dropDelimited (dropDelimited w) ≠ [] := by
        change (frames (dropDelimited (dropDelimited w))).map symDecoder.decode ≠ [] at h
        intro hh
        simp [hh] at h
      have h0 := sym_size he
      have h1 := List.length_pos_iff.mpr hn
      have h2 := rest_cost _ h1
      have h3 := rest_cost w (by omega)
      omega

def extra (a : Act) := if a.output = some 1 then 2 else 0
def additions (a : Act) := extra a + 4*total a
def base (r : Entry) := if Live r.2 then 5 + price r.1 + moveFee r.2 else 0
def chargeRow (r : Entry) := base r + additions r.2

theorem suffix (w : Bits) (h : Live (actDecoder.decode w)) :
    2+extra (actDecoder.decode w) ≤ (dropDelimited (dropDelimited w)).length := by
  let v := dropDelimited (dropDelimited w)
  change symDecoder.decode (dropDelimited v) ≠ none ∨
      symDecoder.decode (undelimit v) ≠ none at h
  have he := length_undelimit_add_dropDelimited_le v
  rw [extra]
  split
  next h' =>
    change symDecoder.decode (undelimit v) = some 1 at h'
    have := sym_size h'
    change 2+2 ≤ v.length
    omega
  change 2+0 ≤ v.length
  rcases h with h|h
  · obtain ⟨n,hn⟩ := Option.ne_none_iff_exists'.mp h
    have h1 := sym_size hn
    have h2 := rest_cost v (by omega)
    omega
  obtain ⟨n,hn⟩ := Option.ne_none_iff_exists'.mp h
  have := sym_size hn
  omega

theorem active (w : Bits) (h : Live (actDecoder.decode w)) :
    4 + moveFee (actDecoder.decode w) + additions (actDecoder.decode w) ≤ w.length := by
  have h1 := suffix w h
  have h2 := rest_cost (dropDelimited w) (by omega)
  have h3 := rest_cost w (by omega)
  have h4 := inside_total w
  rw [additions,moveFee]
  split
  next hh =>
    have hn : undelimit w ≠ [] := by
      change signDecoder.decode (undelimit w) = .pos at hh
      intro he
      rw [he] at hh
      contradiction
    have := List.length_pos_iff.mpr hn
    omega
  omega

theorem inactive (w : Bits) (h : ¬Live (actDecoder.decode w)) :
    additions (actDecoder.decode w) ≤ w.length := by
  have h₀ := length_undelimit_add_dropDelimited_le (dropDelimited w)
  have h₁ := Turing.MultiTapeTM.length_dropDelimited_le w
  have h₂ := inside_total w
  rw [additions,extra,ite_eq_right (by intro he;exact h (.inr (by rw [he];simp)))]
  omega

theorem item (w : Bits) : chargeRow (row w) ≤ w.length := by
  change chargeRow (keyDecoder.decode (undelimit w),actDecoder.decode (dropDelimited w)) ≤ _
  simp only [chargeRow,base]
  split
  next h =>
    have hk := key (undelimit w)
    have ha := active (dropDelimited w) h
    have hw := rest_cost w (by omega)
    omega
  next h =>
    rw [zero_add]
    exact (inactive _ h).trans (Turing.MultiTapeTM.length_dropDelimited_le _)
end QGCT.Fourth
