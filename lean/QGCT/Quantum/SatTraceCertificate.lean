module

public import QGCT.Quantum.SatTracePosition
public import CslibFrontier.Computability.Circuit.NNF.Basic

/-!
# Actual node supports and sibling certificates in a shared NNF
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatTrace

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL
open QGCT.BooleanSemantics QGCT.Quantum.Universal

open scoped Classical

variable {n k d m : ℕ} {p : Program signature n k}

variable {S T U : Block n k} {s t : Signs n k} {x y : BitString n}
    {X : Finset (BitString n)} {I : Type}

variable {N : Type} {C : NNF (Fin (width p)) N}
    {v l r : N} {z : Wire n k}

lemma mass_le (h : S ⊆ T) : mass S ≤ mass T :=
  card_le_card fun _ hi => mem_primary.mpr (h (mem_primary.mp hi))

lemma mass_union (S T : Block n k) : mass (S ∪ T) ≤ mass S + mass T := by
  have he : primary (S ∪ T) = primary S ∪ primary T := by ext;simp
  rw [mass,he]
  exact card_union_le _ _

lemma mass_card (S : Block n k) : mass S ≤ S.card := by
  have he : Function.Injective (Wire.input : Fin n → Wire n k) := fun _ _ => Wire.input.inj
  rw [mass,← card_image_of_injective _ he]
  exact card_le_card (image_subset_iff.mpr fun _ hi => mem_primary.mp hi)

def flip (s : Signs n k) (z : Wire n k) : Signs n k :=
  fun w => if w = z then !(s w) else s w

lemma away (s : Signs n k) (hz : z ∉ S) : agree S (flip s z) s := by
  intro w hw
  exact ite_eq_right (by rintro rfl;exact hz hw)

/-- Every accepting trace is isolated at each individual SAT sign bit. -/
lemma isolated (h : Overlap p) (hn : 2 ≤ n) (x : BitString n) (z : Wire n k) :
    ¬ Accepts p (flip (trace p x) z) := by
  intro he
  obtain ⟨y,hy⟩ := (slice_iff p _).mp he
  have hne : y ≠ x := by
    rintro rfl
    have hs := congrFun hy z
    simp [flip] at hs
  have hs : changes p y x ⊆ {z} := by
    intro w hw
    by_contra he
    apply (mem_filter.mp hw).2
    change trace p y w = trace p x w
    rw [hy,flip,ite_eq_right (mt mem_singleton.mpr he)]
  have ht := (h.distance hne).trans (card_le_card hs)
  rw [card_singleton] at ht
  omega

/-- Sign variables in the syntactic support of a node. -/
def scope (p : Program signature n k) (C : NNF (Fin (width p)) N) (v : N) : Block n k :=
  pull p (C.vars v)

def value (p : Program signature n k) (C : NNF (Fin (width p)) N) (v : N) (s : Signs n k) :=
  C.eval (word p s) v

lemma local_value (C : NNF (Fin (width p)) N) (v : N) :
    Local (scope p C v) (value p C v) :=
  fun _ _ h => C.eval_congr v (word_agree h)

lemma scope_union (hg : C.gate v = .and l r ∨ C.gate v = .and r l ∨
    C.gate v = .or l r ∨ C.gate v = .or r l) :
    scope p C v = scope p C l ∪ scope p C r := by
  unfold scope
  rcases hg with h|h|h|h
  · rw [NNF.vars_and h,pull_union]
  · rw [NNF.vars_and h,pull_union,union_comm]
  · rw [NNF.vars_or h,pull_union]
  · rw [NNF.vars_or h,pull_union,union_comm]

/-- The signs in D suffice to force the sibling. D can be a proper subset
of its syntactic support and may depend on x. -/
def Suffices (p : Program signature n k) (C : NNF (Fin (width p)) N) (x : BitString n)
    (v : N) (D : Block n k) :=
  ∀ s, agree D s (trace p x) → value p C v s = true

/-- A context on the path from the output. -/
def Forces (p : Program signature n k) (C : NNF (Fin (width p)) N) (x : BitString n)
    (v : N) (P : Block n k) :=
  ∀ s, agree P s (trace p x) → value p C v s = true → Accepts p s

lemma Forces.all (h : Overlap p) (hn : 2 ≤ n)
    (he : Forces p C x v S) (hv : value p C v (trace p x) = true) :
    ∀ w, w ∈ S ∪ scope p C v := by
  intro w
  by_contra hw
  obtain ⟨h₁,h₂⟩ := notMem_union.mp hw
  exact isolated h hn x w (he _ (away _ h₁) ((local_value C v _ _ (away _ h₂)).trans hv))

lemma Forces.next_or (he : Forces p C x v S)
    (hg : C.gate v = .or l r ∨ C.gate v = .or r l) : Forces p C x l S := by
  intro s hs hl
  apply he s hs
  unfold value at hl ⊢
  rcases hg with hg|hg <;> simp [NNF.eval_or hg,hl]

lemma Forces.next_and (he : Forces p C x v S)
    (hg : C.gate v = .and l r ∨ C.gate v = .and r l)
    (hf : Suffices p C x r T) : Forces p C x l (S ∪ T) := by
  intro s hs hl
  apply he s (fun w hw => hs w (mem_union_left _ hw))
  have hr := hf s (fun w hw => hs w (mem_union_right _ hw))
  unfold value at hl hr ⊢
  rcases hg with hg|hg <;> simp [NNF.eval_and hg,hl,hr]

lemma Forces.context (he : Forces p C x v S) (hv : value p C v (trace p x) = true)
    (hm : (scope p C v ∩ S).card ≤ m) :
    Context p (scope p C v) (value p C v) m x := by
  refine ⟨_,hm,?_⟩
  intro s ha hb hg
  refine he s ?_ (hg.trans hv)
  intro w hw
  by_cases h : w ∈ scope p C v
  · exact hb w (mem_inter.mpr ⟨h,hw⟩)
  exact ha w (mem_compl.mpr h)

end QGCT.Quantum.SatTrace
