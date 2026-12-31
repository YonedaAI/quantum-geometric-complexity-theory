module

public import QGCT.Quantum.SatEntropyBound
public import QGCT.Quantum.SatRobustLabel

/-!
# Universal support upper bounds even on malformed SAT inputs
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Function
open Cslib Cslib.Circuits.Boolean Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open QGCT.Quantum.SatRoute QGCT.Quantum.SatRobust
open scoped Classical

namespace QGCT.Quantum.SatEntropy

variable {d L M n : ℕ} {F : CNF ℕ} {δ β : ℝ}

open Real (exp log)

open Turing.MultiTapeTM

lemma size_ofBits (w : List Bool) : (ofBits w).size ≤ w.length := by
  apply Nat.size_le.mpr
  induction w with
  | nil => decide
  | cons a w ih =>
    change Nat.bit a (ofBits w) < _
    rw [List.length_cons,pow_succ,Nat.bit_val]
    cases a <;> simp <;> omega

lemma digits_union (S T : Finset ℕ) : digits (S ∪ T) ≤ digits S + digits T := by
  unfold digits
  exact (Nat.le_add_right _ _).trans_eq sum_union_inter

lemma list_bound (g : List Bool → List ℕ)
    (hg : ∀ w, n * digits (g w).toFinset ≤ w.length) (l : List (List Bool)) :
    n * digits (l.map g).flatten.toFinset ≤ (l.map List.length).sum := by
  induction l with
  | nil => simp [digits]
  | cons w l ih =>
    rw [List.map_cons,List.flatten_cons,List.toFinset_append,List.map_cons,List.sum_cons]
    exact (Nat.mul_le_mul_left n (digits_union _ _)).trans
      (by rw [mul_add];exact Nat.add_le_add (hg _) ih)

lemma double (g : List Bool → List ℕ)
    (hg : ∀ w, n * digits (g w).toFinset ≤ w.length) (w : List Bool) :
    (2*n) * digits ((frames w).map g).flatten.toFinset ≤ w.length := by
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left 2 (list_bound g hg _)).trans (Prefix.sizes w)

def name (w : List Bool) := [ofBits (undelimit w)]

lemma name_bound (w : List Bool) : 2 * digits (name w).toFinset ≤ w.length := by
  simp only [name,digits,List.toFinset_cons,List.toFinset_nil,insert_empty_eq,sum_singleton]
  have h₁ := size_ofBits (undelimit w)
  have h₂ := length_undelimit_add_dropDelimited_le w
  omega

lemma flatten_names (l : List (List Bool)) :
    (l.map name).flatten = l.map (fun x => ofBits (undelimit x)) := by
  induction l with
  | nil => rfl
  | cons w l ih => rw [List.map_cons,List.flatten_cons,ih];rfl

/-- Even malformed inputs obey the same total digit cap. Three
successive delimiters each charge a factor of two. -/
theorem decoder_bound (w : List Bool) :
    8 * digits (cnfDecoder.decode w).vars.toFinset ≤ w.length := by
  have hh := double _ (double name name_bound) w
  simpa [CNF.vars,cnfDecoder,Decoder.list,Decoder.pair,Decoder.nat,flatten_names,
    List.map_flatten,Function.comp_def] using hh

def names (F : CNF ℕ) := F.vars.toFinset

def keys (x : BitString L) := names (cnfDecoder.decode (List.ofFn x))

lemma support_eq (x : BitString L) : SatRobust.support x = ↑(keys x) := by
  ext i
  simp [SatRobust.support,keys,names]

lemma names_bound (F : CNF ℕ) : 8 * digits (names F) ≤ (encCNF F).length := by
  simpa only [names,cnfDecoder.decode_enc] using decoder_bound (encCNF F)

lemma keys_bound (x : BitString L) : 8 * digits (keys x) ≤ L := by
  simpa only [keys,names,List.length_ofFn] using decoder_bound (List.ofFn x)

/-- Number of distinct sets of variables decoded from all L-bit
words, including malformed inputs. -/
def count (L : ℕ) := (univ.image (@keys L)).card

lemma all_bound (S : Finset ℕ) (hs : S ∈ univ.image (@keys L)) : 8*digits S ≤ L := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp hs
  exact keys_bound x

theorem bound (hL : 0 < L) :
    (count L:ℝ) ≤ exp (log 2 * (L/8:ℝ) + 1 + 2*Real.sqrt (L/8)) :=
  square_root _ hL all_bound

theorem count_upper (hδ : 1/8 < δ) :
    ∀ᶠ L : ℕ in atTop, count L < 2^⌊δ*L⌋₊ := by
  filter_upwards [asymptotic hδ] with L hL
  exact hL _ all_bound

lemma family_le (U : Finset (BitString L)) (hi : Set.InjOn (@SatRobust.support L) ↑U) :
    U.card ≤ count L := by
  have hj : Set.InjOn (@keys L) ↑U := by
    intro x hx y hy he
    apply hi hx hy
    rw [support_eq,support_eq,he]
  rw [← card_image_of_injOn hj]
  exact card_le_card (image_mono _ (subset_univ _))

/-- No validity or clause width assumption is needed for this
upper bound. It applies in particular to the canonical unit errors. -/
theorem distinct_supports (hδ : 1/8 < δ) :
    ∀ᶠ L : ℕ in atTop, ∀ U : Finset (BitString L), Set.InjOn (@SatRobust.support L) ↑U →
      U.card < 2^⌊δ*L⌋₊ := by
  filter_upwards [count_upper hδ] with L hL U hi
  exact (family_le U hi).trans_lt hL

theorem distinct_formulas (hδ : 1/8 < δ) :
    ∀ᶠ L : ℕ in atTop, ∀ U : Finset (CNF ℕ), (∀ F ∈ U, (encCNF F).length ≤ L) →
      Set.InjOn names ↑U → U.card < 2^⌊δ*L⌋₊ := by
  filter_upwards [asymptotic hδ] with L hL U hl hi
  rw [← card_image_of_injOn hi]
  refine hL _ ?_
  intro S hs
  obtain ⟨F,hF,rfl⟩ := mem_image.mp hs
  exact (names_bound F).trans (hl F hF)

end QGCT.Quantum.SatEntropy
