module

public import QGCT.Quantum.DAGFeedback

/-!
# Correcting an arbitrary causal prediction of a two-way transcript

A prediction for one Alice port can use the address and every earlier
wire visible to Bob, including every earlier message from Alice, on
all addresses simultaneously. On a
given data row, send a correction table only when this prediction is
wrong on at least one *actual* address. Two rows with identical
correction codes have identical outputs on every address.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits QGCT.BooleanSemantics

namespace QGCT.Quantum.DAGCut

variable {n : ℕ} {σ : Signature} {C : Circuit σ n 1} {D : Finset (Fin n)}
  (K : DAGCut C D) {J : Type*}

def visible (w : Wire n C.size) : Prop := K.owner w = false ∨ w ∈ K.ports true

abbrev Past (w : ↥(K.ports true)) :=
  {v : Wire n C.size // v.rank < w.val.rank ∧ K.visible v}

abbrev Forecast (J : Type*) := (w : ↥(K.ports true)) → J → (J → K.Past w → Bool) → Bool

abbrev Table (w : ↥(K.ports true)) := (↥(K.feedback w.val) → Bool) → Bool

def history (I : Interpretation σ Bool) (z : BitString n) (w : ↥(K.ports true)) :
    K.Past w → Bool := fun v => C.program.trace I z v.val

/-- Bob's entire visible past on all queries, at a fixed data row. -/
def batch (I : Interpretation σ Bool) (x : BitString n) (y : J → BitString n)
    (w : ↥(K.ports true)) (j : J) := K.history I (mix D x (y j)) w

def correct (I : Interpretation σ Bool) (x : BitString n) (y : J → BitString n)
    (P : K.Forecast J) (w : ↥(K.ports true)) : Prop :=
  ∀ j, K.sent I true (mix D x (y j)) w = P w j (K.batch I x y w)

def corrections (I : Interpretation σ Bool) (x : BitString n) (y : J → BitString n)
    (P : K.Forecast J) (w : ↥(K.ports true)) : Option (K.Table w) := by
  classical
  exact if K.correct I x y P w then none else some (K.tables I x w)

private lemma remotePort_eq {w : Wire n C.size} {u : ↥(K.ports false)}
    (hu : u ∈ K.remotePort w) : u.val = w := by
  rw [remotePort] at hu
  split at hu
  · exact congrArg Subtype.val (mem_singleton.mp hu)
  · exact (notMem_empty _ hu).elim

lemma feedback_rank (w : Wire n C.size) (u : ↥(K.ports false)) (hu : u ∈ K.feedback w) :
    u.val.rank ≤ w.rank ∧ (K.owner w = true → u.val.rank < w.rank) := by
  cases w with
  | input i =>
    rw [feedback] at hu
    split at hu
    · exact (notMem_empty _ hu).elim
    · rename_i h
      exact ⟨(congrArg Wire.rank (K.remotePort_eq hu)).le,fun ho => (h ho).elim⟩
  | gate g =>
    rw [feedback] at hu
    split at hu
    · obtain ⟨a,_,ha⟩ := mem_biUnion.mp hu
      have h := ((feedback_rank ((C.program.lines g).wires a) u ha).1).trans_lt
        (C.program.rank_lt_of_lines_eq g rfl a)
      exact ⟨h.le, fun _ => h⟩
    · rename_i h
      exact ⟨(congrArg Wire.rank (K.remotePort_eq hu)).le,fun ho => (h ho).elim⟩
termination_by w.rank
decreasing_by subst w; exact C.program.rank_lt_of_lines_eq g rfl a

lemma table_actual (I : Interpretation σ Bool) (x y : BitString n) (w : ↥(K.ports true)) :
    K.tables I x w (fun u => K.sent I false (mix D x y) u.val) =
      K.sent I true (mix D x y) w := by
  rw [tables_lookup]
  apply K.localValue_sent I _ x _ _ (K.owner_port w.property)
  intro i hi
  simp [owner] at hi
  simp [mix,hi]

lemma table_eq_forces (I : Interpretation σ Bool) {x x' : BitString n}
    {y : J → BitString n} (j : J) (w : ↥(K.ports true))
    (ht : K.tables I x w = K.tables I x' w)
    (he : K.batch I x y w = K.batch I x' y w) :
    K.sent I true (mix D x (y j)) w = K.sent I true (mix D x' (y j)) w := by
  rw [← table_actual,← table_actual,ht]
  congr 1
  funext u
  exact congrFun (congrFun he j) ⟨u.val.val,(K.feedback_rank w.val u.val u.property).2
    (K.owner_port w.property),Or.inl (K.owner_port u.val.property)⟩

private lemma port_equal (I : Interpretation σ Bool) {x x' : BitString n}
    {y : J → BitString n} {P : K.Forecast J} (j : J) (w : ↥(K.ports true))
    (hc : K.corrections I x y P w = K.corrections I x' y P w)
    (he : K.batch I x y w = K.batch I x' y w) :
    K.sent I true (mix D x (y j)) w = K.sent I true (mix D x' (y j)) w := by
  classical
  by_cases h : K.correct I x y P w
  · have h' : K.correct I x' y P w := by
      by_contra hn
      simp [corrections,h,hn] at hc
    rw [h j,h' j,he]
  have ht : K.tables I x w = K.tables I x' w := by
    by_cases h' : K.correct I x' y P w
    · simp [corrections,h,h'] at hc
    simpa [corrections,h,h'] using hc
  exact K.table_eq_forces I j w ht he

/-- Induction on the wire rank works simultaneously over all addresses. -/
theorem visible_of_past (I : Interpretation σ Bool) {x x' : BitString n}
    {y : J → BitString n}
    (hc : ∀ w : ↥(K.ports true), K.batch I x y w = K.batch I x' y w →
      ∀ j, K.sent I true (mix D x (y j)) w = K.sent I true (mix D x' (y j)) w) (j : J)
    (w : Wire n C.size) (hw : K.visible w) :
    C.program.trace I (mix D x (y j)) w = C.program.trace I (mix D x' (y j)) w := by
  rcases hw with ho | hp
  · cases w with
    | input i =>
      simp [owner] at ho
      simp [Program.trace,mix,ho]
    | gate g =>
      rw [C.program.trace_gate,C.program.trace_gate]
      congr 1
      funext a
      apply visible_of_past I hc j ((C.program.lines g).wires a)
      by_cases h : K.owner ((C.program.lines g).wires a) = K.alice g
      · exact Or.inl (h.trans ho)
      have he : K.alice g = false := ho
      exact Or.inr (by simpa [he] using K.port_of_read g a h)
  · apply hc ⟨w,hp⟩ _ j
    funext j' v
    exact visible_of_past I hc j' v.val v.property.2
termination_by w.rank
decreasing_by
  · subst w; exact C.program.rank_lt_of_lines_eq g rfl a
  · exact v.property.1

/-- Agreement of the sparse correction tables forces equality throughout
Bob's complete view of each actual execution. -/
theorem visible_equal (I : Interpretation σ Bool) {x x' : BitString n}
    {y : J → BitString n} {P : K.Forecast J}
    (hc : K.corrections I x y P = K.corrections I x' y P) (j : J)
    (w : Wire n C.size) (hw : K.visible w) :
    C.program.trace I (mix D x (y j)) w = C.program.trace I (mix D x' (y j)) w :=
  K.visible_of_past I (fun u he k => K.port_equal I k u (congrFun hc _) he) j w hw

lemma visible_output : K.visible (C.outputs 0) := by
  by_cases h : K.owner (C.outputs 0) = false
  · exact Or.inl h
  exact Or.inr (mem_filter.mpr ⟨mem_univ _,Bool.eq_true_of_not_eq_false h,Or.inl ⟨rfl,rfl⟩⟩)

theorem eval_eq_of_corrections_eq (I : Interpretation σ Bool) {x x' : BitString n}
    {y : J → BitString n} {P : K.Forecast J}
    (hc : K.corrections I x y P = K.corrections I x' y P) (j : J) :
    C.eval I (mix D x (y j)) 0 = C.eval I (mix D x' (y j)) 0 := by
  exact K.visible_equal I hc j _ K.visible_output

theorem corrections_injective {I : Interpretation σ Bool} {f : BooleanFunction n}
    (hc : C.Computes I (single f)) (x : (J → Bool) → BitString n) (y : J → BitString n)
    (h : ∀ d j, f (mix D (x d) (y j)) = d j) (P : K.Forecast J) :
    Function.Injective (fun d => K.corrections I (x d) y P) := by
  intro d e he
  funext j
  have hv := K.eval_eq_of_corrections_eq I he j
  rwa [hc,hc,single_apply,single_apply,h,h] at hv

end QGCT.Quantum.DAGCut
