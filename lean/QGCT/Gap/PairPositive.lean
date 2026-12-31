module

public import QGCT.Gap.PairLower
public import CslibFrontier.Computability.Circuit.Boolean.NotCost

/-!
# Local tests and the values of negated wires

A wire high at the origin must stay high on the selected
rows. If this condition holds at each negation, then the
binary gates pass all directional tests. In particular
the lower bound applies to the positive basis with constants.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n m k : ℕ} {V : Type}

variable {D : BitString n → Prop} {p : Program signature n k} {x y z : Wire n}

def High (D : BitString n → Prop) (x : Wire n) :=
  x (ground n) = true → ∀ a, D a → x a = true

def negatives : {k : ℕ} → Program signature n k → Finset (Wire n)
  | _, .empty => ∅
  | _, .gate p l =>
    if l.op = .not then insert
      (applyGate l.op fun i => p.wireFunction interpretation (l.wires i)) (negatives p)
    else negatives p

def Quiet (D : BitString n → Prop) (p : Program signature n k) :=
  ∀ x ∈ negatives p, High D x

theorem negatives_card (p : Program signature n k) : (negatives p).card ≤ p.cost notCost := by
  induction p with
  | empty => exact le_rfl
  | gate p l ih =>
    change _ ≤ p.cost notCost + notCost l.op
    rw [negatives]
    split
    · rename_i he
      rw [show notCost l.op = 1 by rw [he]; rfl]
      exact (card_insert_le _ _).trans (Nat.add_le_add_right ih 1)
    exact ih.trans (Nat.le_add_right _ _)

theorem valid_and_aux : ∀ a b c d e f : Bool,
    (a = true → c = true ∧ e = true) → (b = true → d = true ∧ f = true) →
    ((c && d) ^^ (a && b)) = true → ((e && f) ^^ (a && b)) = false →
    (c ^^ a) = true ∧ (e ^^ a) = false ∨ (d ^^ b) = true ∧ (f ^^ b) = false := by decide

theorem valid_or_aux : ∀ a b c d e f : Bool,
    (a = true → c = true ∧ e = true) → (b = true → d = true ∧ f = true) →
    ((c || d) ^^ (a || b)) = true → ((e || f) ^^ (a || b)) = false →
    (c ^^ a) = true ∧ (e ^^ a) = false ∨ (d ^^ b) = true ∧ (f ^^ b) = false := by decide

theorem valid_high (o : Op) (v : Fin (signature.Arity o) → Wire n)
    (hv : ∀ i, High D (v i)) : Valid D o v := by
  intro a b ha hb he
  have hu (i) (h : v i (ground n) = true) : v i a = true ∧ v i b = true :=
    ⟨hv i h a ha,hv i h b hb⟩
  cases o with
  | and =>
    rcases valid_and_aux _ _ _ _ _ _ (hu 0) (hu 1) he.1 he.2 with h|h
    · exact ⟨0,h⟩
    exact ⟨1,h⟩
  | or =>
    rcases valid_or_aux _ _ _ _ _ _ (hu 0) (hu 1) he.1 he.2 with h|h
    · exact ⟨0,h⟩
    exact ⟨1,h⟩
  | const t =>
    have h : (t ^^ t) = true := he.1
    simp at h
  | not =>
    have h : normalize (applyGate .not v) = normalize (v 0) := by
      funext s
      change ((!v 0 s) ^^ (!v 0 (ground n))) = (v 0 s ^^ v 0 (ground n))
      simp
    exact ⟨0,h ▸ he⟩

theorem gate_high (o : Op) (v : Fin (signature.Arity o) → Wire n) (hv : ∀ i, High D (v i))
    (hn : o = .not → High D (applyGate o v)) : High D (applyGate o v) := by
  cases o with
  | not => exact hn rfl
  | const t => exact fun h _ _ => h
  | and =>
    intro h a ha
    change (v 0 (ground n) && v 1 (ground n)) = true at h
    exact Bool.and_eq_true_iff.mpr ((Bool.and_eq_true_iff.mp h).imp
      (fun h => hv 0 h a ha) (fun h => hv 1 h a ha))
  | or =>
    intro h a ha
    change (v 0 (ground n) || v 1 (ground n)) = true at h
    exact Bool.or_eq_true_iff.mpr ((Bool.or_eq_true_iff.mp h).imp
      (fun h => hv 0 h a ha) (fun h => hv 1 h a ha))

theorem quiet_check (h : Quiet D p) :
    Checks D p ∧ ∀ x ∈ available interpretation p, High D x := by
  induction p with
  | empty =>
    refine ⟨trivial,?_⟩
    rintro _ ⟨w,rfl⟩
    cases w with
    | input i => exact fun h => Bool.noConfusion h
    | gate i => exact Fin.elim0 i
  | gate p l ih =>
    have hs : negatives p ⊆ negatives (p.gate l) := by
      rw [negatives]
      split <;> simp
    obtain ⟨hc,hv⟩ := ih (fun _ hx => h _ (hs hx))
    have hi (i) := hv _ (show p.wireFunction interpretation (l.wires i) ∈
        available interpretation p from ⟨_,rfl⟩)
    refine ⟨⟨hc,valid_high l.op _ hi⟩,?_⟩
    intro x hx
    rcases Set.mem_insert_iff.mp (available_step p l hx) with rfl | hx
    · exact gate_high l.op _ hi (fun hn => h _ (by rw [negatives,ite_eq_left hn]; exact mem_insert_self _ _))
    exact hv _ hx

theorem positive_checks (hp : p.cost notCost = 0) (D : BitString n → Prop) : Checks D p := by
  have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero ((negatives_card p).trans hp.le))
  exact (quiet_check (p:=p) (D:=D) (by simp [Quiet,he])).1

theorem positive_lower {q : Program signature (m*7) k} (hm : 0 < m)
    (hf : target m ∈ available interpretation q) (hp : q.cost notCost = 0) :
    11*m ≤ q.cost binaryCost + 1 :=
  checked_lower hm hf (positive_checks hp _)

end QGCT.Gap.PairTests
