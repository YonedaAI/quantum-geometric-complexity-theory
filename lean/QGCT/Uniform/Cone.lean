module

public import QGCT.Uniform.Palette
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Clocked
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.CourseOfValues
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Tactic.PolyTime

/-!
# A polynomial-time sparse set for each computable propagation bound

At stage n we inspect earlier marks with only n-1 steps of clock.
Each previously marked length must already have produced its unary
bound before another length can be marked. No running-time assumption
on the machine computing the bound enters the polynomial-time test.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Complexity Cslib.Encoding Filter
open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open Cslib.ForMathlib.List (courseOfValues courseOfValuesVal courseOfValues_eq length_courseOfValues)

namespace QGCT.Uniform.Cone

def done (d : Desc) (a n : ℕ) := (runWord d (encUnary a) (n-1)).isSome

theorem poly_done (d : Desc) :
    ComputableInPolyTime (fun p : ℕ × ℕ => done d p.1 p.2)
      (encProd encUnary encUnary) encBool := by
  polytime [done]

theorem clock {g : ℕ → ℕ} (h : IsComputable g encUnary encUnary) :
    ∃ d, (∀ a n, 0 < n → done d a n = true → g a < n) ∧
      ∀ a, ∀ᶠ n in atTop, done d a n = true := by
  obtain ⟨k,S,hfin,tm,ht⟩ := isComputable_iff.mp h
  have := Fintype.ofFinite S
  let e : S ↪ ℕ := (Fintype.equivFin S).toEmbedding.trans Fin.valEmbedding
  refine ⟨desc e eBit tm,?_,?_⟩
  · intro a n hn he
    obtain ⟨u,hu,ho⟩ := ht a
    obtain ⟨o,he⟩ := Option.isSome_iff_exists.mp he
    have h₁ := runWord_mono (Nat.le_max_left (n-1) u) he
    have h₂ := runWord_desc_of_halted e tm hu (Nat.le_max_right (n-1) u)
    have heq := Option.some.inj (h₁.symm.trans (h₂.trans (congrArg some ho)))
    have hl := length_le_of_runWord_eq_some he
    rw [heq,encUnary_apply,List.length_replicate] at hl
    omega
  intro a
  obtain ⟨u,hu,_⟩ := ht a
  filter_upwards [eventually_gt_atTop u] with n hn
  unfold done
  rw [runWord_desc_of_halted e tm hu (show u ≤ n-1 by omega)]
  rfl

variable (d : Desc)

def step (T : List ℕ) := if T.any (fun a => !(a == 0) && !(done d a T.length))
  then 0 else T.length

def table (n : ℕ) := courseOfValues (step d) n
def mark (n : ℕ) := step d (table d n)

@[simp] theorem table_length (n : ℕ) : (table d n).length = n :=
  length_courseOfValues (step d) n

theorem mark_le (n : ℕ) : mark d n ≤ n := by
  simp [mark,step]
  split <;> omega

theorem poly_step : ComputableInPolyTime (step d) (encList encUnary) encUnary := by
  have := poly_done d
  unfold step
  fun_prop

theorem poly_mark : ComputableInPolyTime (mark d) encUnary encUnary := by
  have ht : ComputableInPolyTime (table d) encUnary (encList encUnary) :=
    .courseOfValues (poly_step d) .id fun _ i hi => by
      have he : courseOfValuesVal (step d) i = mark d i := rfl
      simpa only [encUnary_apply,List.length_replicate,he] using (mark_le d i).trans hi.le
  exact (poly_step d).comp ht

theorem mark_pos (n : ℕ) : 0 < mark d n ↔
    0 < n ∧ ∀ i < n, 0 < mark d i → done d (mark d i) n = true := by
  have h : table d n = (List.range n).map (mark d) := courseOfValues_eq (step d) n
  rw [mark,step,table_length]
  simp [h,Nat.pos_iff_ne_zero,not_and]
  exact and_comm

theorem mark_eq {n : ℕ} (hn : 0 < mark d n) : mark d n = n := by
  unfold mark step at *
  rw [table_length] at *
  split at hn <;> simp_all

theorem unbounded (h : ∀ a, ∀ᶠ n in atTop, done d a n = true) (b : ℕ) :
    ∃ n > b, 0 < mark d n := by
  by_contra! hh
  have hf : ∀ᶠ n in atTop, ∀ i : Fin (b+1), done d i n = true :=
    eventually_all.mpr (fun _ => h _)
  obtain ⟨n,he,hn⟩ := (hf.and (eventually_gt_atTop b)).exists
  apply (hh n hn).not_gt
  refine (mark_pos d n).mpr ⟨by omega,fun i _ hi => ?_⟩
  have hib : i ≤ b := le_of_not_gt fun hlt => (hh i hlt).not_gt hi
  exact he ⟨mark d i,(mark_le d i).trans_lt (Nat.lt_succ_of_le hib)⟩

def sparse : Set Word := {x | x = encUnary x.length ∧ 0 < mark d x.length}

theorem sparse_poly : sparse d ∈ P encBits := by
  refine ⟨fun x : Word => (x == encUnary x.length) && decide (0 < mark d x.length),
    ?_,fun x => by simp [sparse]⟩
  have := poly_mark d
  fun_prop

theorem sparse_infinite (h : ∀ a, ∀ᶠ n in atTop, done d a n = true) :
    (sparse d).Infinite := by
  intro hf
  obtain ⟨b,hb⟩ := (hf.image List.length).bddAbove
  obtain ⟨n,hn,he⟩ := unbounded d h b
  have hm : encUnary n ∈ sparse d := by simpa [sparse,encUnary_apply] using he
  have ht : (encUnary n).length ≤ b := hb ⟨_,hm,rfl⟩
  simp [encUnary_apply,hn.not_ge] at ht

def Far (g : ℕ → ℕ) (x y : Word) : Prop :=
  (x.length < y.length ∧ g x.length < y.length) ∨
    (y.length < x.length ∧ g y.length < x.length)

theorem escape_unary {g : ℕ → ℕ} (h : IsComputable g encUnary encUnary) :
    ∃ Q : Set Word, Q ∈ P encBits ∧ Q.Infinite ∧ (∀ x ∈ Q, x = encUnary x.length) ∧
      ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → Far g x y := by
  obtain ⟨m,hs,ha⟩ := clock h
  refine ⟨sparse m,sparse_poly m,sparse_infinite m ha,fun _ hx => hx.1,?_⟩
  have hlt {i j : ℕ} (hi : 0 < mark m i) (hj : 0 < mark m j) (hij : i < j) :
      g i < j := by
    obtain ⟨hj',he⟩ := (mark_pos m j).mp hj
    simpa only [mark_eq m hi] using hs _ _ hj' (he _ hij hi)
  rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ hne
  rcases lt_trichotomy x.length y.length with hl|hl|hl
  · exact Or.inl ⟨hl,hlt hx' hy' hl⟩
  · exact (hne (hx.trans ((congrArg encUnary hl).trans hy.symm))).elim
  exact Or.inr ⟨hl,hlt hy' hx' hl⟩

theorem escape {g : ℕ → ℕ} (h : IsComputable g encUnary encUnary) :
    ∃ Q : Set Word, Q ∈ P encBits ∧ Q.Infinite ∧
      ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → Far g x y := by
  obtain ⟨Q,hq,hi,_,he⟩ := escape_unary h
  exact ⟨Q,hq,hi,he⟩

end QGCT.Uniform.Cone
