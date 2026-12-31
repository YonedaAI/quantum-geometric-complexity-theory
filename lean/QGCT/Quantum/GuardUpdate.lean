module

public import QGCT.Quantum.GuardChart

/-!
# A local substitution invariant

Each signed replacement has its own certificate on original traces.
Substituting once imports at most two such certificates per original
gate, even when a replacement is used at many gates.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean QGCT.Quantum.Components QGCT.Quantum.Scope

namespace QGCT.Quantum.Guard.Chart

variable {n k P : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)}
    (D : Chart C A)

structure Update where
  remaining : Finset (Fin n)
  sub : remaining ⊆ D.active
  kept : Finset (Fin C.size)
  output : D.out ∈ kept
  hard : D.binary ⊆ kept
  value : BitString n
  same : ∀ g, Fixed value D.z (D.context g)
  add : Wire n C.size → Finset (Fin n)
  op : Wire n C.size → Atom (Wire n C.size)
  free : ∀ w, Disjoint (add w) remaining
  before : ∀ g w, w ∈ (D.form g).deps → ∀ h, Wire.gate h ∈ (op w).deps → h ∈ kept ∧ h < g
  explain : ∀ w x, Fixed x value (add w) → (op w).eval (traceAt C x) = traceAt C x w

namespace Update

variable {D} (T : D.Update)

def apply : Chart C A where
  active := T.remaining
  sub := T.sub.trans D.sub
  live := T.kept
  out := D.out
  output := D.output
  keep := T.output
  z := T.value
  context g := D.context g ∪ (D.form g).deps.biUnion T.add
  free g := by
    refine disjoint_union_left.mpr ⟨(D.free g).mono_right T.sub,?_⟩
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨w,_,h⟩ := mem_biUnion.mp hi
    exact disjoint_left.mp (T.free w) h hj
  form g := (D.form g).subst T.op
  prior g p h := by
    obtain ⟨w,hw,he⟩ := mem_biUnion.mp ((D.form g).deps_subst T.op h)
    exact T.before _ _ hw _ he
  hard g h := T.hard (D.mem_binary.mpr (by_contra (fun hn => Form.thin_subst hn T.op h)))
  explain g x h := by
    rw [Form.eval_subst]
    refine ((D.form g).congr_eval (y:=traceAt C x) ?_).trans (D.explain g x ?_)
    · intro w hw
      exact T.explain w x fun i hi => h i (mem_union_right _ (mem_biUnion.mpr ⟨w,hw,hi⟩))
    exact fun i hi => (h i (mem_union_left _ hi)).trans (T.same _ _ hi)

lemma binary : T.apply.binary ⊆ D.binary := by
  intro g hg
  exact D.mem_binary.mpr (by_contra fun hn => Form.thin_subst hn T.op
    (T.apply.mem_binary.mp hg))

lemma bound (hd : D.Bound P) {b : ℕ} (h : ∀ w, (T.add w).card ≤ b) :
    T.apply.Bound (P+2*b) := by
  intro g
  refine (card_union_le _ _).trans (Nat.add_le_add (hd g) ?_)
  exact (Scope.Masking.Anchors.union_cost fun w _ => h w).trans
    (Nat.mul_le_mul_right b (D.form g).card_deps)

end Update

end QGCT.Quantum.Guard.Chart
