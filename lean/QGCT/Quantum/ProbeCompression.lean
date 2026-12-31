module

public import QGCT.BooleanSemantics.Rectangles
public import CslibFrontier.Computability.Circuit.CriticalPath
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi

/-!
# Compressing the responses of a shared Boolean circuit

Fix a set of query coordinates and a table on the remaining inputs. A wire
is live when changing the query can change its actual value for some table.
Charge a gate only if no earlier wire determines its response by a unary
Boolean operation, even allowing that operation to depend on the table.
Encoding the remaining unary operations gives a bound in terms of the
number of charged gates. All wires may be shared, and liveness refers
only to the prescribed tests.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits QGCT.BooleanSemantics

namespace QGCT.Quantum

structure IndexProbe (n : ℕ) (J : Type) where
  block : Finset (Fin n)
  table : (J → Bool) → BitString n
  query : J → BitString n

namespace IndexProbe

variable {n : ℕ} {J : Type} {σ : Signature} (P : IndexProbe n J)
  (C : Circuit σ n 1) (I : Interpretation σ Bool)

def input (d : J → Bool) (j : J) : BitString n := mix P.block (P.query j) (P.table d)

def Reads (f : BooleanFunction n) : Prop := ∀ d j, f (P.input d j) = d j

def signal (w : Wire n C.size) (d : J → Bool) (j : J) : Bool :=
  C.program.trace I (P.input d j) w

def Live (w : Wire n C.size) : Prop :=
  ∃ d j k, P.signal C I w d j ≠ P.signal C I w d k

lemma fixed {w : Wire n C.size} (h : ¬P.Live C I w) (d : J → Bool) (j k : J) :
    P.signal C I w d j = P.signal C I w d k := by
  by_contra he
  exact h ⟨d,j,k,he⟩

lemma live_input {i : Fin n} (h : P.Live C I (.input i)) : i ∈ P.block := by
  obtain ⟨d,j,k,he⟩ := h
  by_contra hi
  exact he (by simp [signal,input,mix,hi])

lemma signal_gate (g : Fin C.size) (d : J → Bool) (j : J) :
    P.signal C I (.gate g) d j =
      I (C.program.lines g).op (fun a => P.signal C I ((C.program.lines g).wires a) d j) := by
  change C.program.eval I _ g = _
  rw [← C.program.lines_eval]
  rfl

lemma live_argument {g : Fin C.size} (h : P.Live C I (.gate g)) :
    ∃ a, P.Live C I ((C.program.lines g).wires a) := by
  obtain ⟨d,j,k,he⟩ := h
  by_contra! ha
  apply he
  rw [signal_gate,signal_gate]
  exact congrArg _ (funext fun a => P.fixed C I (ha a) d j k)

/-- The decoder may be a different unary operation at each table. -/
def FactorsThrough (w v : Wire n C.size) : Prop :=
  ∀ d, ∃ u : Bool → Bool, ∀ j, P.signal C I w d j = u (P.signal C I v d j)

open Classical in
def merges : Finset (Fin C.size) :=
  univ.filter fun g => P.Live C I (.gate g) ∧
    ∀ v : Wire n C.size, v.rank < (Wire.gate g : Wire n C.size).rank →
      ¬P.FactorsThrough C I (.gate g) v

@[simp] lemma mem_merges {g : Fin C.size} : g ∈ P.merges C I ↔
    P.Live C I (.gate g) ∧ ∀ v : Wire n C.size,
      v.rank < (Wire.gate g : Wire n C.size).rank → ¬P.FactorsThrough C I (.gate g) v := by
  classical
  simp only [merges,mem_filter,mem_univ,true_and]

lemma two_arguments [Nonempty J] {g : Fin C.size} (hw : P.Live C I (.gate g))
    (hg : ∀ a, ¬P.FactorsThrough C I (.gate g) ((C.program.lines g).wires a)) :
    ∃ a b, a ≠ b ∧ P.Live C I ((C.program.lines g).wires a) ∧
      P.Live C I ((C.program.lines g).wires b) := by
  classical
  let k : J := Classical.choice inferInstance
  obtain ⟨a,ha⟩ := P.live_argument C I hw
  by_contra h
  apply hg a
  intro d
  refine ⟨fun c => I (C.program.lines g).op (fun b =>
    if a = b then c else P.signal C I ((C.program.lines g).wires b) d k), ?_⟩
  intro j
  rw [signal_gate]
  apply congrArg
  funext b
  by_cases hb : a = b
  · subst b
    simp
  rw [ite_eq_right hb]
  exact P.fixed C I (fun h' => h ⟨a,b,hb,ha,h'⟩) d j k

/-- In particular, a charged gate has at least two live inputs. -/
lemma merge_arguments [Nonempty J] {g : Fin C.size} (hg : g ∈ P.merges C I) :
    ∃ a b, a ≠ b ∧ P.Live C I ((C.program.lines g).wires a) ∧
      P.Live C I ((C.program.lines g).wires b) := by
  obtain ⟨hw,hg⟩ := (P.mem_merges C I).mp hg
  exact P.two_arguments C I hw (fun a => hg _ (C.program.rank_lt_of_lines_eq g rfl a))

/-- Up to a unary operation that may depend arbitrarily on the table,
a wire's response is determined by earlier merge responses. -/
private theorem fold [Nonempty J] (w : Wire n C.size) :
    ∃ (u : (J → Bool) → Bool → Bool) (z : (J → Bool) → J → Bool),
      (∀ d j, P.signal C I w d j = u d (z d j)) ∧
      ∀ d e, (∀ g ∈ P.merges C I, (Wire.gate g : Wire n C.size).rank ≤ w.rank →
        P.signal C I (.gate g) d = P.signal C I (.gate g) e) → z d = z e := by
  classical
  let k : J := Classical.choice inferInstance
  by_cases hw : P.Live C I w
  swap
  · exact ⟨fun d _ => P.signal C I w d k, fun _ _ => false,
      fun d j => P.fixed C I hw d j k, fun _ _ _ => rfl⟩
  cases w with
  | input i =>
    have hi := P.live_input C I hw
    exact ⟨fun _ => id, fun _ j => P.query j i,
      fun _ _ => by simp [signal,input,mix,hi], fun _ _ _ => rfl⟩
  | gate g =>
    by_cases hg : g ∈ P.merges C I
    · exact ⟨fun _ => id, P.signal C I (.gate g), fun _ _ => rfl,
        fun _ _ h => h g hg le_rfl⟩
    have hv : ∃ v : Wire n C.size, v.rank < (Wire.gate g : Wire n C.size).rank ∧
        P.FactorsThrough C I (.gate g) v := by
      by_contra! h
      exact hg ((P.mem_merges C I).mpr ⟨hw,h⟩)
    obtain ⟨v,hv,hf⟩ := hv
    obtain ⟨u,z,hu,hz⟩ := fold v
    choose φ hφ using hf
    refine ⟨fun d => φ d ∘ u d, z, fun d j => ?_, fun d e h => ?_⟩
    · rw [hφ d j,hu d j]
      rfl
    · exact hz d e (fun g' hg' hr => h _ hg' (hr.trans hv.le))
termination_by w.rank
decreasing_by subst w; exact hv

/-- Each input wire of a merge and the final wire need one unary map. -/
def stops : Finset (Wire n C.size) :=
  insert (C.outputs 0) ((P.merges C I).biUnion fun g => univ.image (C.program.lines g).wires)

lemma stops_card {r : ℕ} (hr : ∀ g, σ.Arity (C.program.lines g).op ≤ r) :
    (P.stops C I).card ≤ (P.merges C I).card * r + 1 := by
  unfold stops
  refine (card_insert_le _ _).trans (Nat.add_le_add_right (card_biUnion_le.trans ?_) _)
  have h := sum_le_sum (s := P.merges C I) (fun g _ =>
    (card_image_le (f := (C.program.lines g).wires) (s := univ)).trans
      (show (univ : Finset (Fin (σ.Arity (C.program.lines g).op))).card ≤ r by
        simpa using hr g))
  simpa using h

variable [Nonempty J]

private def unary (w : Wire n C.size) := (P.fold C I w).choose

private lemma agree_wire (w : Wire n C.size) {d e : J → Bool}
    (hu : P.unary C I w d = P.unary C I w e)
    (h : ∀ g ∈ P.merges C I, (Wire.gate g : Wire n C.size).rank ≤ w.rank →
      P.signal C I (.gate g) d = P.signal C I (.gate g) e) :
    P.signal C I w d = P.signal C I w e := by
  obtain ⟨z,hz,hc⟩ := (P.fold C I w).choose_spec
  funext j
  unfold unary at hu
  rw [hz d,hz e,hc d e h,hu]

private lemma agree_merge {d e : J → Bool}
    (hu : ∀ w ∈ P.stops C I, P.unary C I w d = P.unary C I w e)
    (g : Fin C.size) (hg : g ∈ P.merges C I) :
    P.signal C I (.gate g) d = P.signal C I (.gate g) e := by
  funext j
  rw [signal_gate,signal_gate]
  apply congrArg
  funext a
  apply congrFun _ j
  apply P.agree_wire C I _ (hu _ (mem_insert_of_mem (mem_biUnion.mpr
    ⟨g,hg,mem_image.mpr ⟨a,mem_univ _,rfl⟩⟩)))
  intro g' hg' hlt
  exact agree_merge hu g' hg'
termination_by (Wire.gate g : Wire n C.size).rank
decreasing_by exact lt_of_le_of_lt hlt (C.program.rank_lt_of_lines_eq g rfl a)

/-- The logarithmic subfunction count uses only genuinely live merges,
even if the underlying DAG has many more syntactic paths. -/
theorem table_bound [Fintype J] {f : BooleanFunction n}
    (hc : C.Computes I (single f)) (hp : P.Reads f) :
    Fintype.card J ≤ 2 * (P.stops C I).card := by
  classical
  let code (d : J → Bool) (w : ↥(P.stops C I)) := P.unary C I w.val d
  have hinj : Function.Injective code := by
    intro d e he
    have hu (w) (hw : w ∈ P.stops C I) := congrFun he ⟨w,hw⟩
    have hout := P.agree_wire C I (C.outputs 0) (d := d) (e := e)
      (hu _ (mem_insert_self _ _)) (fun g hg _ => P.agree_merge C I hu g hg)
    funext j
    have h := congrFun hout j
    change C.eval I (P.input d j) 0 = C.eval I (P.input e j) 0 at h
    rwa [hc,hc,single_apply,single_apply,hp d j,hp e j] at h
  have h := Fintype.card_le_of_injective code hinj
  simp only [Fintype.card_fun,Fintype.card_coe,Fintype.card_bool,← pow_mul] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

theorem merge_bound [Fintype J] {f : BooleanFunction n}
    (hc : C.Computes I (single f)) (hp : P.Reads f)
    (hr : ∀ g, σ.Arity (C.program.lines g).op ≤ 2) :
    Fintype.card J ≤ 4 * (P.merges C I).card + 2 := by
  have h := P.table_bound C I hc hp
  have h' := P.stops_card C I hr
  omega

end IndexProbe
end QGCT.Quantum
