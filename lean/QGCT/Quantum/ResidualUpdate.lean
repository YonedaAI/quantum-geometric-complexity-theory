module

public import QGCT.Quantum.ResidualActivation

/-!
# Signed substitution with an arbitrary change certificate

Every old exposed signal is replaced by at most one new signal.
This keeps the support bound independent of the number of
successive literal or constant substitutions.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

namespace Frame

variable {n k K P : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)}
    {π : BitString n → Prop}
    (D : Frame C A π)

structure Update where
  remaining : Finset (Fin n)
  sub : remaining ⊆ D.active
  kept : Finset (Fin C.size)
  smaller : kept ⊆ D.live
  output : D.out ∈ kept
  hard : D.binary ⊆ kept
  value : BitString n
  same : ∀ g, Fixed value D.z (D.context g)
  add : Wire n C.size → Finset (Fin n)
  op : Wire n C.size → Atom (Wire n C.size)
  free : ∀ w, Disjoint (add w) remaining
  before : ∀ g w, w ∈ D.cause g → ∀ h, Wire.gate h ∈ (op w).deps → h ∈ kept ∧ h < g
  explain : ∀ w x, π x → Fixed x value (add w) → (op w).eval (traceAt C x) = traceAt C x w

namespace Update

variable {D} (T : D.Update)

def more (g : Fin C.size) := D.context g ∪ (D.cause g).biUnion T.add

lemma respects {x : BitString n} {g : Fin C.size} (h : Fixed x T.value (T.more g)) :
    Fixed x D.z (D.context g) :=
  fun i hi => (h i (mem_union_left _ hi)).trans (T.same _ _ hi)

lemma imports {x : BitString n} {g : Fin C.size} (h : Fixed x T.value (T.more g))
    {w : Wire n C.size} (hw : w ∈ D.cause g) : Fixed x T.value (T.add w) :=
  fun i hi => h i (mem_union_right _ (mem_biUnion.mpr ⟨w,hw,hi⟩))

def extended (g : Fin C.size) := (D.cause g).biUnion fun w => (T.op w).deps

def apply : Frame C A π where
  active := T.remaining
  sub := T.sub.trans D.sub
  live := T.kept
  out := D.out
  output := D.output
  keep := T.output
  z := T.value
  context := T.more
  free g := by
    refine disjoint_union_left.mpr ⟨(D.free g).mono_right T.sub,?_⟩
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨w,_,h⟩ := mem_biUnion.mp hi
    exact disjoint_left.mp (T.free w) h hj
  form g := (D.form g).subst T.op
  prior g p h := by
    obtain ⟨w,hw,he⟩ := mem_biUnion.mp ((D.form g).deps_subst T.op h)
    exact T.before _ _ (D.covers _ hw) _ he
  hard g h := T.hard (D.mem_binary.mpr (by_contra (fun hn => Form.thin_subst hn T.op h)))
  explain g hg x px h := by
    rw [Form.eval_subst]
    refine ((D.form g).congr_eval (y:=traceAt C x) ?_).trans
      (D.explain g (T.smaller hg) x px (T.respects h))
    exact fun w hw => T.explain w x px (T.imports h (D.covers _ hw))
  cause := T.extended
  earlier g p hp := by
    obtain ⟨w,hw,he⟩ := mem_biUnion.mp hp
    exact T.before _ _ hw _ he
  covers g _ h := by
    obtain ⟨w,hw,he⟩ := mem_biUnion.mp ((D.form g).deps_subst T.op h)
    exact mem_biUnion.mpr ⟨w,D.covers _ hw,he⟩
  inactive g _ x y px py hv hx he := by
    obtain ⟨w,hw,hh⟩ := D.changed px py (fun i hi => hv i (fun h => hi (T.sub h)))
      (T.respects hx) he
    have hx' := T.imports hx hw
    have hy' : Fixed y T.value (T.add w) :=
      fun i hi => (hv _ (disjoint_left.mp (T.free w) hi)).symm.trans (hx' _ hi)
    by_contra! hn
    exact hh ((T.explain _ _ px hx').symm.trans (((T.op w).congr_eval
      (fun u hu => hn u (mem_biUnion.mpr ⟨w,hw,hu⟩))).trans (T.explain _ _ py hy')))

lemma binary : T.apply.binary ⊆ D.binary := by
  intro g hg
  exact D.mem_binary.mpr (by_contra fun hn => Form.thin_subst hn T.op
    (T.apply.mem_binary.mp hg))

lemma bound (hk : D.bounded K) (hd : D.Bound P) {b : ℕ} (h : ∀ w, (T.add w).card ≤ b) :
    T.apply.Bound (P+K*b) := by
  intro g
  refine (card_union_le _ _).trans (Nat.add_le_add (hd g) ?_)
  exact (Scope.Masking.Anchors.union_cost fun w _ => h w).trans
    (Nat.mul_le_mul_right b (hk g))

lemma bounded (hk : D.bounded K) : T.apply.bounded K := by
  intro g
  have h (w : Wire n C.size) (_ : w ∈ D.cause g) : (T.op w).deps.card ≤ 1 := by
    cases T.op w <;> simp [Atom.deps]
  exact (Scope.Masking.Anchors.union_cost h).trans (by simpa using hk g)

end Update

end Frame

end QGCT.Quantum.Residual
