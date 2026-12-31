module

public import QGCT.Gap.IsolationTrace
public import QGCT.Gap.FullConstruction

/-!
# Trading a constant argument for a deleted operation

Treat an originally constant output separately, so that
the restricted program can retain every such output
without compromising the promised savings.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {ρ : BitString r → BitString n} {S T : Pool n} {Z : Finset (Wire n)}
  {f x y z : Wire n} {p : Program signature n k}

variable {o : Op} {v : Fin (signature.Arity o) → Wire n} {u : Wire r}

def Static (x : Wire n) := ∃ c, x = fun _ => c

theorem static_normal (h : Static x) : normalize x = fun _ => false := by
  obtain ⟨c,rfl⟩ := h
  funext a
  simp [normalize]

theorem static_flat (h : Static x) (ρ : BitString r → BitString n) : Flat ρ x := by
  obtain ⟨c,rfl⟩ := h
  exact fun _ => rfl

theorem nonstatic_binary (h : ¬ Static (applyGate o v)) :
    Cslib.Circuits.Boolean.binaryCost o + notCost o = 1 := by
  cases o with
  | const b => exact (h ⟨b,rfl⟩).elim
  | and | or | not => rfl

def credit (ρ : BitString r → BitString n) (o : Op)
    (v : Fin (signature.Arity o) → Wire n) :=
  if Gone ρ o v ∧ ¬ Static (applyGate o v) then 1 else 0

theorem credit_binary (ρ : BitString r → BitString n) (o : Op)
    (v : Fin (signature.Arity o) → Wire n) :
    credit ρ o v ≤ Cslib.Circuits.Boolean.binaryCost o := by
  unfold credit
  split
  · next h => exact h.1.1.ge
  exact Nat.zero_le _

def refund (ρ : BitString r → BitString n) (p : Program signature n k) :=
  ((drops ρ p).erase (fun _ => false)).card

theorem refund_step (ρ : BitString r → BitString n) (p : Program signature n k)
    (l : Line signature n k) :
    refund ρ (p.gate l) ≤ refund ρ p +
      credit ρ l.op (fun i => p.wireFunction interpretation (l.wires i)) := by
  let v := fun i => p.wireFunction interpretation (l.wires i)
  change ((if Gone ρ l.op v then insert (normalize (applyGate l.op v)) (drops ρ p)
      else drops ρ p).erase (fun _ => false)).card ≤ refund ρ p + credit ρ l.op v
  unfold refund
  split
  · next hg =>
    by_cases hs : Static (applyGate l.op v)
    · rw [static_normal hs,erase_insert_eq_erase]
      exact Nat.le_add_right _ _
    rw [credit,ite_eq_left ⟨hg,hs⟩]
    exact (card_le_card (show
      (insert (normalize (applyGate l.op v)) (drops ρ p)).erase (fun _ => false) ⊆
        insert (normalize (applyGate l.op v)) ((drops ρ p).erase (fun _ => false)) from by
      intro x hx
      obtain ⟨hn,hx⟩ := mem_erase.mp hx
      exact mem_insert.mpr ((mem_insert.mp hx).imp_right fun ha => mem_erase.mpr ⟨hn,ha⟩))).trans
        (card_insert_le _ _)
  exact Nat.le_add_right _ _

theorem simplify (hh : ∃ i, Flat ρ (v i)) :
    Flat ρ (applyGate o v) ∨ ∃ i, applyGate o v ∘ ρ = v i ∘ ρ := by
  obtain ⟨i,hi⟩ := hh
  cases o with
  | const b => exact Or.inl (fun _ => rfl)
  | not =>
    fin_cases i
    exact Or.inl (fun a => congrArg Bool.not (hi a))
  | and =>
    change Flat ρ (fun s => v 0 s && v 1 s) ∨
      ∃ i, (fun s => v 0 s && v 1 s) ∘ ρ = v i ∘ ρ
    cases he : v i (ρ (ground r)) with
    | false =>
      left
      have hc (s) := (hi s).trans he
      rcases (show i = 0 ∨ i = 1 from by fin_cases i <;> decide) with rfl|rfl <;>
        intro s <;> simp [hc]
    | true =>
      have hc (s) := (hi s).trans he
      rcases (show i = 0 ∨ i = 1 from by fin_cases i <;> decide) with rfl|rfl
      · exact Or.inr ⟨1,by funext s; simp [hc]⟩
      exact Or.inr ⟨0,by funext s; simp [hc]⟩
  | or =>
    change Flat ρ (fun s => v 0 s || v 1 s) ∨
      ∃ i, (fun s => v 0 s || v 1 s) ∘ ρ = v i ∘ ρ
    cases he : v i (ρ (ground r)) with
    | true =>
      left
      have hc (s) := (hi s).trans he
      rcases (show i = 0 ∨ i = 1 from by fin_cases i <;> decide) with rfl|rfl <;>
        intro s <;> simp [hc]
    | false =>
      have hc (s) := (hi s).trans he
      rcases (show i = 0 ∨ i = 1 from by fin_cases i <;> decide) with rfl|rfl
      · exact Or.inr ⟨1,by funext s; simp [hc]⟩
      exact Or.inr ⟨0,by funext s; simp [hc]⟩

end QGCT.Gap.PairTests.Isolation
