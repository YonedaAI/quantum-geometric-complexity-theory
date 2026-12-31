module

public import QGCT.Quantum.CounterEntropyOpen

/-!
# The high nonlinear traces recover every later opening bit given the rest
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.CounterEntropy

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.Echo QGCT.Quantum.Parity
open QGCT.Quantum.Nonlinear

variable {n m k t h d : ℕ} {x y : BitString n}

open scoped Classical

variable {J : Type} {P Q : (J → Bool) → Bool} {i j : J}
    {a a' : J → Bool} {b : Bool} {A B S : Finset J}

variable [Fintype J]

variable {f : BooleanFunction n} {T : Test f J} {C : Circuit signature n 1}

variable [NeZero n]

def Across (T : Test f J) (A B : Finset J) :=
  ∀ j ∈ B, ∀ i ∈ A, early T i < early T j ∧ early T j < late T i

omit [Fintype J] [NeZero n] in
lemma one_block (p : Pulse.Paired T) (S : Finset J) : Blocks T 1 S :=
  ⟨fun i _ => early_lt p i,fun _ _ _ _ h => h⟩

lemma high_pair (p : Pulse.Paired T) (hp : Across T A B) (hd : 2*d < A.card)
    (s : ℕ) (j : J) (hj : j ∈ B) (b : Bool) :
    ∃ g ∈ high T (Counter.counter n s) d, T.signal (Counter.counter n s) g =
      bond b (prior (early T j) ∘ T.row) (bit (early T j) ∘ T.row) :=
  (internal s (early T j) b).high_gate (open_fork p (hp j hj)) hd

private lemma split_bit (x y : Bool) :
    (x ^^ y) = (combine true x y && !combine false x y) := by
  cases x <;> cases y <;> rfl

lemma recover_low (p : Pulse.Paired T) (hp : Across T A B) (hd : 2*d < A.card)
    (s : ℕ) (j : J) (hj : j ∈ B)
    (he : ∀ g ∈ high T (Counter.counter n s) d,
      T.signal (Counter.counter n s) g a = T.signal (Counter.counter n s) g a') :
    scan (T.row a) ((early T j).val+1) = scan (T.row a') ((early T j).val+1) := by
  have same (b) : combine b (scan (T.row a) (early T j).val) (T.row a (early T j)) =
      combine b (scan (T.row a') (early T j).val) (T.row a' (early T j)) := by
    obtain ⟨g,hg,e⟩ := high_pair p hp hd s j hj b
    have h := he g hg
    rw [e] at h
    exact h
  rw [scan,scan,current,split_bit,split_bit,same true,same false]

theorem recover (p : Pulse.Paired T) (hr : Function.Injective T.right)
    (hp : Across T A B) (hd : 2*d < A.card) (s : ℕ)
    (he : ∀ g ∈ high T (Counter.counter n s) d,
      T.signal (Counter.counter n s) g a = T.signal (Counter.counter n s) g a')
    (hu : ∀ i ∉ B, a i = a' i) : a = a' := by
  apply (one_block p B).recover (t:=0) (by decide) p hr hu
  intro g hg
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hg
  unfold Test.signal
  rw [Nat.add_zero,gate_read _ (early T j).isLt,gate_read _ (early T j).isLt]
  exact recover_low p hp hd s j hj he


end QGCT.Quantum.CounterEntropy
