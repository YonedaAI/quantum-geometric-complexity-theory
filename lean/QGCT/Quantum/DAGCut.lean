module

public import QGCT.Quantum.CommunicationIndex
public import QGCT.BooleanSemantics.BalancedCut
public import CslibFrontier.Computability.Circuit.CriticalPath

/-!
# Directed bandwidth across a cut of a Boolean DAG

Color the inputs by their owners and assign every gate arbitrarily to one
of the two parties. A value is sent once if the other side reads its wire,
even when its fanout is large. Bob must also learn the designated output.
Local evaluation with the crossing values supplied as parameters allows
feedback in both directions. Acyclicity ensures consistency of the resulting
transcript on the original circuit.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits
open QGCT.BooleanSemantics

namespace QGCT.Quantum

variable {n : ℕ} {σ : Signature}

/-- The cut fixes the input split D. Gate ownership is unrestricted.
The owner bit true means Alice, false means Bob. -/
structure DAGCut (C : Circuit σ n 1) (D : Finset (Fin n)) where
  alice : Fin C.size → Bool

namespace DAGCut

variable {C : Circuit σ n 1} {D : Finset (Fin n)}

def owner (K : DAGCut C D) : Wire n C.size → Bool :=
  Wire.elim (fun i => decide (i ∈ D)) K.alice

/-- Distinct source wires carrying information from side s to the other
side. The final readout by Bob counts if Alice owns the output wire. -/
def ports (K : DAGCut C D) (s : Bool) : Finset (Wire n C.size) :=
  univ.filter fun w => K.owner w = s ∧
    ((s = true ∧ w = C.outputs 0) ∨
      ∃ k : Fin C.size, K.alice k ≠ s ∧ ∃ j, (C.program.lines k).wires j = w)

abbrev Message (K : DAGCut C D) (s : Bool) := ↥(K.ports s) → Bool

lemma owner_port (K : DAGCut C D) {s : Bool} {w : Wire n C.size}
    (h : w ∈ K.ports s) : K.owner w = s := (mem_filter.mp h).2.1

lemma port_of_read (K : DAGCut C D) (k : Fin C.size) (j)
    (h : K.owner ((C.program.lines k).wires j) ≠ K.alice k) :
    (C.program.lines k).wires j ∈ K.ports (!K.alice k) := by
  have he : K.owner ((C.program.lines k).wires j) = (!K.alice k) := by
    cases h₁ : K.owner ((C.program.lines k).wires j) <;>
      cases h₂ : K.alice k <;> simp_all
  exact mem_filter.mpr ⟨mem_univ _, he, Or.inr ⟨k, by simp, j, rfl⟩⟩

def sent (K : DAGCut C D) (I : Interpretation σ Bool) (s : Bool)
    (x : BitString n) : K.Message s :=
  fun w => C.program.trace I x w.val

def remote (K : DAGCut C D) {s : Bool} (a : K.Message s) (w : Wire n C.size) : Bool :=
  if h : w ∈ K.ports s then a ⟨w, h⟩ else false

/-- Evaluate one party's gates, looking up each incoming wire instead of
running any remote gate. A value at an unread remote wire is immaterial. -/
def localValue (K : DAGCut C D) (I : Interpretation σ Bool) (s : Bool)
    (x : BitString n) (a : K.Message (!s)) : Wire n C.size → Bool
  | .input i => if K.owner (.input i) = s then x i else K.remote a (.input i)
  | .gate k => if K.alice k = s then I (C.program.lines k).op
      (fun j => K.localValue I s x a ((C.program.lines k).wires j)) else K.remote a (.gate k)
termination_by w => w.rank
decreasing_by exact C.program.rank_lt_of_lines_eq k rfl j

def reply (K : DAGCut C D) (I : Interpretation σ Bool) (s : Bool)
    (x : BitString n) (a : K.Message (!s)) : K.Message s :=
  fun w => K.localValue I s x a w.val

lemma localValue_remote (K : DAGCut C D) (I : Interpretation σ Bool) (s : Bool)
    (x : BitString n) (a : K.Message (!s)) (w : Wire n C.size) (hw : K.owner w ≠ s) :
    K.localValue I s x a w = K.remote a w := by
  cases w with
  | input i => rw [localValue, ite_eq_right hw]
  | gate k =>
    change K.alice k ≠ s at hw
    rw [localValue, ite_eq_right hw]

/-- A party evaluating with the actual incoming values obtains the actual
value at every wire that it owns. -/
theorem localValue_sent (K : DAGCut C D) (I : Interpretation σ Bool)
    (x y : BitString n) (w : Wire n C.size) (s : Bool) (hw : K.owner w = s)
    (hy : ∀ i, K.owner (.input i) = s → y i = x i) :
    K.localValue I s y (K.sent I (!s) x) w = C.program.trace I x w := by
  subst s
  cases w with
  | input i => rw [localValue, ite_eq_left rfl]; exact hy i rfl
  | gate k =>
    change K.localValue I (K.alice k) y (K.sent I (!K.alice k) x) (.gate k) = C.program.eval I x k
    rw [localValue, ite_eq_left rfl, ← C.program.lines_eval I x k]
    unfold Line.eval
    congr 1
    funext j
    change _ = C.program.trace I x ((C.program.lines k).wires j)
    by_cases hj : K.owner ((C.program.lines k).wires j) = K.alice k
    · exact K.localValue_sent I x y _ _ hj hy
    · rw [localValue_remote _ _ _ _ _ _ hj, remote, dite_eq_left (K.port_of_read k j hj)]
      rfl
termination_by w.rank
decreasing_by subst w; exact C.program.rank_lt_of_lines_eq k rfl j

theorem reply_sent (K : DAGCut C D) (I : Interpretation σ Bool)
    (x : BitString n) (s : Bool) :
    K.reply I s x (K.sent I (!s) x) = K.sent I s x := by
  funext w
  exact K.localValue_sent I x x _ _ (K.owner_port w.property) (fun _ _ => rfl)

/-- Conversely, any locally consistent pair of messages yields exactly the
global trace. Ranks decrease on every argument, including crossing arguments. -/
theorem glue (K : DAGCut C D) (I : Interpretation σ Bool)
    (x : BitString n) (z : Bool → BitString n) (a : ∀ s, K.Message s)
    (hz : ∀ i, z (K.owner (.input i)) i = x i)
    (ha : ∀ s, K.reply I s (z s) (a (!s)) = a s)
    (w : Wire n C.size) (s : Bool) (hw : K.owner w = s) :
    K.localValue I s (z s) (a (!s)) w = C.program.trace I x w := by
  subst s
  cases w with
  | input i => rw [localValue, ite_eq_left rfl]; exact hz i
  | gate k =>
    change K.localValue I (K.alice k) (z (K.alice k)) (a (!K.alice k)) (.gate k) = C.program.eval I x k
    rw [localValue, ite_eq_left rfl, ← C.program.lines_eval I x k]
    unfold Line.eval
    congr 1
    funext j
    change _ = C.program.trace I x ((C.program.lines k).wires j)
    by_cases hj : K.owner ((C.program.lines k).wires j) = K.alice k
    · exact K.glue I x z a hz ha _ _ hj
    · have hp := K.port_of_read k j hj
      rw [localValue_remote _ _ _ _ _ _ hj, remote, dite_eq_left hp, ← ha (!K.alice k)]
      exact K.glue I x z a hz ha _ _ (K.owner_port hp)
termination_by w.rank
decreasing_by all_goals subst w; exact C.program.rank_lt_of_lines_eq k rfl j

/-- For a mixed input, agreement between the two local computations certifies
both messages and Bob's answer, even if Alice owns the final output wire. -/
theorem crossing (K : DAGCut C D) (I : Interpretation σ Bool) (x y : BitString n)
    (a : K.Message true) (b : K.Message false)
    (ha : K.reply I true x b = a) (hb : K.reply I false y a = b) :
    K.sent I true (mix D x y) = a ∧ K.sent I false (mix D x y) = b ∧
      C.eval I (mix D x y) 0 = K.localValue I false y a (C.outputs 0) := by
  let z (s : Bool) := if s then x else y
  let u : ∀ s, K.Message s := fun | true => a | false => b
  have hz (i : Fin n) : z (K.owner (.input i)) i = mix D x y i := by
    by_cases hi : i ∈ D <;> simp [owner, z, mix, hi]
  have hu (s : Bool) : K.reply I s (z s) (u (!s)) = u s := by
    cases s
    · exact hb
    · exact ha
  have hsent (s : Bool) : K.sent I s (mix D x y) = u s := by
    rw [← hu s]
    funext w
    exact (K.glue I _ _ _ hz hu _ _ (K.owner_port w.property)).symm
  refine ⟨hsent true, hsent false, ?_⟩
  by_cases ho : K.owner (C.outputs 0) = false
  · exact (K.glue I _ _ _ hz hu _ _ ho).symm
  · have hp : C.outputs 0 ∈ K.ports true :=
      mem_filter.mpr ⟨mem_univ _, Bool.eq_true_of_not_eq_false ho, Or.inl ⟨rfl, rfl⟩⟩
    rw [localValue_remote _ _ _ _ _ _ ho, remote, dite_eq_left (show C.outputs 0 ∈ K.ports (!false) from hp)]
    exact congrFun (hsent true) ⟨_, hp⟩

/-- Pointwise transfer of equality of Alice's reply functions to equality of
communication rows. This allows any number of alternating crossings. -/
theorem eval_eq_of_reply_eq (K : DAGCut C D) (I : Interpretation σ Bool)
    {x x' : BitString n} (h : K.reply I true x = K.reply I true x') (y : BitString n) :
    C.eval I (mix D x y) 0 = C.eval I (mix D x' y) 0 := by
  let z := mix D x y
  let a := K.sent I true z
  let b := K.sent I false z
  have ha : K.reply I true x b = a := by
    funext w
    apply K.localValue_sent I z x _ _ (K.owner_port w.property)
    intro i hi
    simp [owner] at hi
    simp [z, mix, hi]
  have hb : K.reply I false y a = b := by
    funext w
    apply K.localValue_sent I z y _ _ (K.owner_port w.property)
    intro i hi
    simp [owner] at hi
    simp [z, mix, hi]
  exact (K.crossing I x y a b ha hb).2.2.trans
    (K.crossing I x' y a b ((congrFun h b).symm.trans ha) hb).2.2.symm

/-- Total bandwidth counts a crossing wire once, regardless of fanout. -/
def bandwidth (K : DAGCut C D) : ℕ := (K.ports true).card + (K.ports false).card

/-- Complete transcripts label an accepting rectangle cover. -/
theorem rectangleCover (K : DAGCut C D) {I : Interpretation σ Bool} {f : BooleanFunction n}
    (hc : C.Computes I (single f)) : RectangleCover D f (BitString K.bandwidth) := by
  let e : K.Message true × K.Message false ≃ BitString K.bandwidth :=
    Fintype.equivOfCardEq (by
      simp only [Message, BitString, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_coe, Fintype.card_fin]
      rw [bandwidth, pow_add])
  let label (x : BitString n) := e (K.sent I true x, K.sent I false x)
  refine ⟨fun k x => f x = true ∧ label x = k, fun x => ⟨fun hx => ⟨_, hx, rfl⟩,
    fun ⟨_, hx, _⟩ => hx⟩, ?_⟩
  rintro k x y ⟨_, hx⟩ ⟨hy, hy'⟩
  obtain ⟨h1, h2⟩ := Prod.mk.inj (e.injective (hx.trans hy'.symm))
  have ha : K.reply I true x (K.sent I false y) = K.sent I true y := by
    rw [← h2, ← h1]
    exact K.reply_sent I x true
  have hb : K.reply I false y (K.sent I true y) = K.sent I false y := K.reply_sent I y false
  obtain ⟨h₁, h₂, hout⟩ := K.crossing I x y _ _ ha hb
  have hyout := (K.crossing I y y _ _ (K.reply_sent I y true) hb).2.2
  have he : mix D y y = y := by funext i; simp [mix]
  rw [he] at hyout
  constructor
  · rw [hc, single_apply] at hout hyout
    exact hout.trans (hyout.symm.trans hy)
  · unfold label
    rw [h₁, h₂]
    exact hy'

/-- For every coloring of every DAG and any balanced partition of
nondiagonal arcs, the total number of distinct crossing wires is linear
in the vertex count, up to an explicit logarithmic term. -/
theorem balanced_bandwidth {m : ℕ} {C : Circuit σ (m * m) 1}
    {D : Finset (Fin (m * m))} (K : DAGCut C D) {I : Interpretation σ Bool}
    {f : BooleanFunction (m * m)} (hc : C.Computes I (single f))
    (hf : CycleSandwich f) (hD : Balanced D) :
    m ≤ K.bandwidth + 4 + Nat.clog 2 m / 2 :=
  (K.rectangleCover hc).balanced_bits hf hD

/-- Balanced row cuts admit the slightly sharper central-binomial estimate. -/
theorem balanced_row_bandwidth {m : ℕ} {C : Circuit σ ((2 * m) * (2 * m)) 1}
    {S : Finset (Fin (2 * m))} (K : DAGCut C (rowSplit S)) {I : Interpretation σ Bool}
    {f : BooleanFunction ((2 * m) * (2 * m))} (hc : C.Computes I (single f))
    (hf : CycleSandwich f) (hS : S.card = m) :
    2 * m ≤ K.bandwidth + 2 + Nat.clog 2 m / 2 :=
  (K.rectangleCover hc).balanced_rows hf hS

end DAGCut

end QGCT.Quantum
