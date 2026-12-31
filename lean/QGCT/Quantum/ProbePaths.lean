module

public import QGCT.Quantum.ProbeBound

/-!
# Input paths in the unfolded DAG

For a fixed probe, let R(w) be all responses at w, closed under unary
postprocessing. Unary compression cannot increase |R|. A gate requiring
both arguments increases it by at most four times the product of the
two cardinalities. For live w this gives 4|R(w)| ≤ 16^L(w), where
L counts paths from query inputs, with multiplicity.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits QGCT.BooleanSemantics

namespace QGCT.Quantum.IndexProbe

variable {n : ℕ} {J : Type} {σ : Signature} (P : IndexProbe n J)
  (C : Circuit σ n 1) (I : Interpretation σ Bool)

def addPaths (σ : Signature) : Interpretation σ ℕ := fun _ x => ∑ a, x a

def leaves (w : Wire n C.size) : ℕ :=
  C.program.trace (addPaths σ) (fun i => if i ∈ P.block then 1 else 0) w

lemma leaves_gate (g : Fin C.size) :
    P.leaves C (.gate g) = ∑ a, P.leaves C ((C.program.lines g).wires a) :=
  C.program.trace_gate _ _ g

variable [Fintype J]

open Classical in
def responses (w : Wire n C.size) : Finset (J → Bool) :=
  univ.image (fun h : (J → Bool) × (Bool → Bool) => h.2 ∘ P.signal C I w h.1)

lemma response (w : Wire n C.size) (d : J → Bool) :
    P.signal C I w d ∈ P.responses C I w := by
  classical
  exact mem_image.mpr ⟨(d,id),mem_univ _,rfl⟩

lemma input_responses (i : Fin n) (hi : i ∈ P.block) :
    (P.responses C I (.input i)).card ≤ 4 := by
  classical
  let S := univ.image (fun u : Bool → Bool => fun j => u (P.query j i))
  have hs : P.responses C I (.input i) ⊆ S := by
    intro f hf
    obtain ⟨⟨d,u⟩,_,rfl⟩ := mem_image.mp hf
    exact mem_image.mpr ⟨u,mem_univ _,by funext j; simp [signal,input,mix,hi]⟩
  apply (card_le_card hs).trans
  apply card_image_le.trans
  simp

lemma through_le {w v : Wire n C.size} (h : P.FactorsThrough C I w v) :
    (P.responses C I w).card ≤ (P.responses C I v).card := by
  classical
  apply card_le_card
  intro f hf
  obtain ⟨⟨d,u⟩,_,rfl⟩ := mem_image.mp hf
  obtain ⟨a,ha⟩ := h d
  exact mem_image.mpr ⟨(d,u ∘ a),mem_univ _,by funext j; simp [ha]⟩

omit [Fintype J] in
lemma through_live {w v : Wire n C.size} (h : P.FactorsThrough C I w v)
    (hw : P.Live C I w) : P.Live C I v := by
  obtain ⟨d,j,k,he⟩ := hw
  obtain ⟨a,ha⟩ := h d
  rw [ha j,ha k] at he
  exact ⟨d,j,k,fun heq => he (congrArg a heq)⟩

lemma binary_responses (g : Fin C.size) (a b : Fin (σ.Arity (C.program.lines g).op))
    (hab : a ≠ b) (hr : σ.Arity (C.program.lines g).op ≤ 2) :
    (P.responses C I (.gate g)).card ≤
      4 * ((P.responses C I ((C.program.lines g).wires a)).card *
        (P.responses C I ((C.program.lines g).wires b)).card) := by
  classical
  let R := P.responses C I ((C.program.lines g).wires a)
  let S := P.responses C I ((C.program.lines g).wires b)
  let f (x : (Bool → Bool) × (J → Bool) × (J → Bool)) (j : J) :=
    x.1 (I (C.program.lines g).op (fun c => if a = c then x.2.1 j else x.2.2 j))
  have hs : P.responses C I (.gate g) ⊆ (univ ×ˢ (R ×ˢ S)).image f := by
    intro y hy
    obtain ⟨⟨d,u⟩,_,rfl⟩ := mem_image.mp hy
    refine mem_image.mpr ⟨(u,_,_),mem_product.mpr ⟨mem_univ _,mem_product.mpr
      ⟨P.response C I _ d,P.response C I _ d⟩⟩,?_⟩
    funext j
    simp only [f,Function.comp_apply,signal_gate]
    apply congrArg
    apply congrArg
    funext c
    rcases (show c = a ∨ c = b by omega) with rfl | rfl <;> simp [hab] <;> rfl
  apply (card_le_card hs).trans
  apply card_image_le.trans
  simp [R,S]

theorem response_bound [Nonempty J] (hr : ∀ g, σ.Arity (C.program.lines g).op ≤ 2)
    (w : Wire n C.size) (hw : P.Live C I w) :
    4 * (P.responses C I w).card ≤ 16 ^ P.leaves C w := by
  classical
  cases w with
  | input i =>
    have hi := P.live_input C I hw
    have h := P.input_responses C I i hi
    simp only [leaves,Program.trace_input,hi,ite_true,pow_one]
    omega
  | gate g =>
    by_cases h : ∃ a, P.FactorsThrough C I (.gate g) ((C.program.lines g).wires a)
    · obtain ⟨a,ha⟩ := h
      apply (Nat.mul_le_mul_left 4 (P.through_le C I ha)).trans
      apply (response_bound hr _ (P.through_live C I ha hw)).trans
      rw [leaves_gate]
      exact Nat.pow_le_pow_right (by decide)
        (single_le_sum (f := fun a => P.leaves C ((C.program.lines g).wires a))
          (fun _ _ => Nat.zero_le _) (mem_univ a))
    push Not at h
    obtain ⟨a,b,hab,ha,hb⟩ := P.two_arguments C I hw h
    have hv := response_bound hr _ ha
    have hu := response_bound hr _ hb
    have he : P.leaves C ((C.program.lines g).wires a) +
        P.leaves C ((C.program.lines g).wires b) ≤ P.leaves C (.gate g) := by
      rw [leaves_gate]
      apply le_trans _ (sum_le_sum_of_subset (s := {a,b}) (subset_univ _))
      rw [sum_pair hab]
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 16) he)
    rw [pow_add]
    apply le_trans _ (Nat.mul_le_mul hv hu)
    have h' := P.binary_responses C I g a b hab (hr g)
    linarith only [h']
termination_by w.rank
decreasing_by all_goals subst w; exact C.program.rank_lt_of_lines_eq g rfl _

theorem leaf_bound [Nonempty J] (hj : 2 ≤ Fintype.card J)
    {f : BooleanFunction n} (hc : C.Computes I (single f)) (hp : P.Reads f)
    (hr : ∀ g, σ.Arity (C.program.lines g).op ≤ 2) :
    Fintype.card J + 2 ≤ 4 * P.leaves C (C.outputs 0) := by
  classical
  have he (d : J → Bool) : P.signal C I (C.outputs 0) d = d := by
    funext j
    change C.eval I (P.input d j) 0 = d j
    rw [hc,single_apply,hp d j]
  have hl : P.Live C I (C.outputs 0) := by
    obtain ⟨j,k,hjk⟩ := Fintype.one_lt_card_iff.mp hj
    exact ⟨fun i => decide (j = i),j,k,by simp [he,hjk]⟩
  have ha : P.responses C I (C.outputs 0) = univ := by
    apply eq_univ_of_forall
    intro d
    exact (he d) ▸ P.response C I (C.outputs 0) d
  have h := P.response_bound C I hr _ hl
  rw [ha,card_univ,Fintype.card_fun,Fintype.card_bool,Nat.mul_comm 4,
    show (4 : ℕ) = 2 ^ 2 by decide,show (16 : ℕ) = 2 ^ 4 by decide,
    ← pow_add,← pow_mul] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

end QGCT.Quantum.IndexProbe
