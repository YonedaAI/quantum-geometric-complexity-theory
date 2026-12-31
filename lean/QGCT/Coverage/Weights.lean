module

public import QGCT.Coverage.Scale

/-!
# Fractional gate tests

Each index represents a set of available functions containing all inputs.
A gate fails at that index if its arguments are present and its result
is absent. The only budget assumption concerns the total weight failing
each single gate, independently of all other gates.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Coverage

variable {Ω : Type*} [Fintype Ω] {n : ℕ}

structure Weights (Ω : Type*) where
  val : Ω → ℝ
  nonneg (i) : 0 ≤ val i

namespace Weights

variable (w : Weights Ω)

def total (t : Ω → ℝ) := ∑ i, w.val i * t i

lemma mono {f g : Ω → ℝ} (h : ∀ i, f i ≤ g i) : w.total f ≤ w.total g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (w.nonneg i)

lemma zero : w.total (fun _ => 0) = 0 := by simp [total]

lemma add (f g : Ω → ℝ) : w.total (fun i => f i + g i) = w.total f + w.total g := by
  simp [total, mul_add, sum_add_distrib]

lemma smul (c : ℝ) (f : Ω → ℝ) : w.total (fun i => c * f i) = c * w.total f := by
  unfold total
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma average {ι : Type*} [Fintype ι] (f : Ω → ι → ℝ) :
    w.total (fun i => 𝔼 x, f i x) = 𝔼 x, w.total (fun i => f i x) := by
  simp only [total, mul_expect, expect_sum_comm]

lemma avg_le {ι : Type*} [Fintype ι] [Nonempty ι] {f : Ω → ι → ℝ} {c : ℝ}
    (h : ∀ x, w.total (fun i => f i x) ≤ c) : w.total (fun i => 𝔼 x, f i x) ≤ c := by
  rw [average]
  exact expect_le univ_nonempty fun x _ => h x

end Weights

/-- Weighted failure of each gate with no choice of circuit involved. -/
structure Legal (w : Weights Ω) (A : Ω → Pool n) (c : ℝ) : Prop where
  nonneg : 0 ≤ c
  free (i : Ω) (j : Fin n) : coord j ∈ A i
  gate (o : Op) (v : Fin (signature.Arity o) → Fn n) :
    w.total (fun i => ind ((∀ j, v j ∈ A i) ∧ applyGate o v ∉ A i)) ≤ c

variable {w : Weights Ω} {A : Ω → Pool n} {c : ℝ}

/-- Given a premise B on indices, the total weight where f is absent. -/
def cost (w : Weights Ω) (A : Ω → Pool n) (B : Ω → Prop) (f : Fn n) :=
  w.total (fun i => ind (B i ∧ f ∉ A i))

namespace Legal

theorem restrict {A : Ω → Pool (n+1)} (L : Legal w A c) :
    Legal w (fun i => pull (A i)) c where
  nonneg := L.nonneg
  free i j := L.free i j.succ
  gate o v := L.gate o (fun j => up (v j))

variable (L : Legal w A c)

include L

theorem const (b : Bool) : w.total (fun i => miss (A i) (fun _ => b)) ≤ c := by
  have h := L.gate (.const b) Fin.elim0
  have he : applyGate (n := n) (.const b) Fin.elim0 = fun _ => b := rfl
  rw [he] at h
  simpa [miss, signature] using h

theorem input (B : Ω → Prop) (j : Fin n) : cost w A B (coord j) = 0 := by
  unfold cost
  simp [L.free, ind, Weights.zero]

theorem unary (B : Ω → Prop) (f : Fn n) :
    cost w A B (fun x => !f x) ≤ cost w A B f + c := by
  let v : Fin (signature.Arity .not) → Fn n := fun _ => f
  apply le_trans _ (add_le_add le_rfl (L.gate .not v))
  unfold cost
  rw [← w.add]
  apply w.mono
  intro i
  change ind (B i ∧ (fun x => !f x) ∉ A i) ≤
    ind (B i ∧ f ∉ A i) + ind ((∀ _ : Fin 1, f ∈ A i) ∧ (fun x => !f x) ∉ A i)
  by_cases hB : B i <;> by_cases hf : f ∈ A i <;>
    by_cases ht : (fun x => !f x) ∈ A i <;> norm_num [hB, hf, ht, ind]

theorem binary (B : Ω → Prop) (f g : Fn n) (o : Op)
    (v : Fin (signature.Arity o) → Fn n) (hv : ∀ j, v j = f ∨ v j = g) :
    cost w A B (applyGate o v) ≤ cost w A B f + cost w A B g + c := by
  apply le_trans _ (add_le_add le_rfl (L.gate o v))
  unfold cost
  rw [← w.add, ← w.add]
  apply w.mono
  intro i
  have h₁ := ind_nonneg (B i ∧ f ∉ A i)
  have h₂ := ind_nonneg (B i ∧ g ∉ A i)
  have h₃ := ind_nonneg ((∀ j, v j ∈ A i) ∧ applyGate o v ∉ A i)
  by_cases h : B i ∧ applyGate o v ∉ A i
  · rw [ind_of _ h]
    by_cases hf : f ∈ A i
    · by_cases hg : g ∈ A i
      · have hall : ∀ j, v j ∈ A i := by
          intro j
          rcases hv j with he | he
          · exact he.symm ▸ hf
          · exact he.symm ▸ hg
        rw [ind_of _ (And.intro hall h.2)]
        linarith
      rw [ind_of _ (And.intro h.1 hg)]
      linarith
    rw [ind_of _ (And.intro h.1 hf)]
    linarith
  rw [ind_not _ h]
  exact add_nonneg (add_nonneg h₁ h₂) h₃

theorem and_cost (B : Ω → Prop) (f g : Fn n) :
    cost w A B (meet f g) ≤ cost w A B f + cost w A B g + c := by
  exact L.binary B f g .and (fun i => if i = 0 then f else g)
    (fun j => by split <;> simp)

theorem or_cost (B : Ω → Prop) (f g : Fn n) :
    cost w A B (fun x => f x || g x) ≤ cost w A B f + cost w A B g + c := by
  exact L.binary B f g .or (fun i => if i = 0 then f else g)
    (fun j => by split <;> simp)

omit L in
lemma supplied {B : Ω → Prop} {f : Fn n} (h : ∀ i, B i → f ∈ A i) :
    cost w A B f = 0 := by
  have he (i : Ω) : ind (B i ∧ f ∉ A i) = 0 := ind_not _ (fun e => e.2 (h i e.1))
  simp only [cost, he, Weights.zero]

theorem and_test (f g : Fn n) : w.total (fun i => event (A i) f g (meet f g)) ≤ c := by
  let B := fun i => f ∈ A i ∧ g ∈ A i
  have h := L.and_cost B f g
  rw [supplied (f := f) (fun _ h => h.1), supplied (f := g) (fun _ h => h.2), zero_add, zero_add] at h
  simpa only [cost, event, B, and_assoc] using h

theorem xor_test (f g : Fn n) : w.total (fun i => event (A i) f g (plus f g)) ≤ 4*c := by
  let B := fun i => f ∈ A i ∧ g ∈ A i
  let j : Fn n := fun x => f x || g x
  have hf : cost w A B f = 0 := supplied (fun _ h => h.1)
  have hg : cost w A B g = 0 := supplied (fun _ h => h.2)
  have hj : cost w A B j ≤ c := by simpa only [hf, hg, zero_add] using L.or_cost B f g
  have eq : plus f g = meet j (fun x => !meet f g x) := by
    funext x
    simp only [meet, j, plus]
    cases f x <;> cases g x <;> rfl
  have hc : cost w A B (plus f g) ≤ 4*c := by
    rw [eq]
    linarith only [L.and_cost B j (fun x => !meet f g x), L.unary B (meet f g), hj,
      L.and_cost B f g, hf, hg]
  simpa only [cost, event, B, and_assoc] using hc

theorem mux_test (j : Fin n) (f g : Fn n) :
    w.total (fun i => event (A i) f g (mux (coord j) f g)) ≤ 4*c := by
  let B := fun i => f ∈ A i ∧ g ∈ A i
  have hf : cost w A B f = 0 := supplied (fun _ h => h.1)
  have hg : cost w A B g = 0 := supplied (fun _ h => h.2)
  let u := coord j
  let v : Fn n := fun x => !u x
  have hv : cost w A B v ≤ c := by simpa only [L.input B j, zero_add] using L.unary B (coord j)
  have eq : mux u f g = fun x => meet u f x || meet v g x := by
    funext x
    simp only [mux, meet, v]
    cases u x <;> simp
  have hc : cost w A B (mux u f g) ≤ 4*c := by
    rw [eq]
    have hu : cost w A B u = 0 := L.input B j
    linarith only [L.or_cost B (meet u f) (meet v g), L.and_cost B u f, L.and_cost B v g,
      hu, hv, hf, hg]
  simpa only [cost, event, B, and_assoc, u] using hc

end Legal

end QGCT.Coverage
