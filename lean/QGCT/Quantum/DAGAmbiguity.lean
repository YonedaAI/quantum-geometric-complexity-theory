module

public import QGCT.Quantum.DAGEntropy
public import QGCT.Quantum.SparseBoxes

/-!
# Conditional information in an actual two-way execution

For each data row, keep just the response-table cells at which another
row can first diverge. The other row must agree on all earlier visible
wires for every address. The disputed cell must be used at the same
actual address in both rows. These partial assignments to response
tables define pairwise disjoint subcubes, giving a lower bound on the
mean number of disputed cells.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits QGCT.BooleanSemantics

namespace QGCT.Quantum.DAGCut

variable {n : ℕ} {σ : Signature} {C : Circuit σ n 1} {D : Finset (Fin n)}
  (K : DAGCut C D) {J : Type*}

abbrev Cell := (w : ↥(K.ports true)) × (↥(K.feedback w.val) → Bool)

def entry (I : Interpretation σ Bool) (x : BitString n) (a : K.Cell) : Bool :=
  K.tables I x a.1 a.2

def incoming (I : Interpretation σ Bool) (z : BitString n) (w : ↥(K.ports true)) :
    ↥(K.feedback w.val) → Bool := fun u => K.sent I false z u.val

lemma incoming_eq (I : Interpretation σ Bool) {x x' : BitString n} {y : J → BitString n}
    {w : ↥(K.ports true)} (he : K.batch I x y w = K.batch I x' y w) (j : J) :
    K.incoming I (mix D x (y j)) w = K.incoming I (mix D x' (y j)) w := by
  funext u
  exact congrFun (congrFun he j) ⟨u.val.val,(K.feedback_rank w.val u.val u.property).2
    (K.owner_port w.property),Or.inl (K.owner_port u.val.property)⟩

variable (I : Interpretation σ Bool) (x : (J → Bool) → BitString n) (y : J → BitString n)

/-- An alternative row with matching past gives a different actual
answer on this port for this address. -/
def diverges (d e : J → Bool) (w : ↥(K.ports true)) (j : J) : Prop :=
  K.batch I (x d) y w = K.batch I (x e) y w ∧
    K.sent I true (mix D (x d) (y j)) w ≠ K.sent I true (mix D (x e) (y j)) w

/-- Only those lookup cells that occur in a conditional divergence. -/
def disputed (d : J → Bool) : Finset K.Cell := by
  classical
  exact univ.filter fun a => ∃ e j, K.diverges I x y d e a.1 j ∧
    K.incoming I (mix D (x d) (y j)) a.1 = a.2

def ambiguous (d : J → Bool) : Finset ↥(K.ports true) := by
  classical
  exact univ.filter fun w => ∃ e j, K.diverges I x y d e w j

theorem mem_disputed (d : J → Bool) (a : K.Cell) :
    a ∈ K.disputed I x y d ↔ ∃ e j, K.diverges I x y d e a.1 j ∧
      K.incoming I (mix D (x d) (y j)) a.1 = a.2 := by
  classical
  simp only [disputed,mem_filter,mem_univ,true_and]

theorem mem_ambiguous (d : J → Bool) (w : ↥(K.ports true)) :
    w ∈ K.ambiguous I x y d ↔ ∃ e j, K.diverges I x y d e w j := by
  classical
  simp only [ambiguous,mem_filter,mem_univ,true_and]

/-- Two different rows conflict at a common disputed cell. -/
theorem conflict {f : BooleanFunction n} (hc : C.Computes I (single f))
    (h : ∀ d j, f (mix D (x d) (y j)) = d j) (d e : J → Bool)
    (he : ∀ a ∈ K.disputed I x y d, a ∈ K.disputed I x y e →
      K.entry I (x d) a = K.entry I (x e) a) : d = e := by
  have hs (w : ↥(K.ports true)) (hw : K.batch I (x d) y w = K.batch I (x e) y w) (j : J) :
      K.sent I true (mix D (x d) (y j)) w = K.sent I true (mix D (x e) (y j)) w := by
    by_contra hn
    let a : K.Cell := ⟨w,K.incoming I (mix D (x d) (y j)) w⟩
    have ha : a ∈ K.disputed I x y d := (K.mem_disputed _ _ _ d a).mpr ⟨e,j,⟨hw,hn⟩,rfl⟩
    have ha' : a ∈ K.disputed I x y e := (K.mem_disputed _ _ _ e a).mpr
      ⟨d,j,⟨hw.symm,Ne.symm hn⟩,(K.incoming_eq I hw j).symm⟩
    have ht := he a ha ha'
    change K.tables I (x d) w (K.incoming I (mix D (x d) (y j)) w) =
      K.tables I (x e) w (K.incoming I (mix D (x d) (y j)) w) at ht
    apply hn
    exact (K.table_actual I (x d) (y j) w).symm.trans (ht.trans
      ((congrArg (K.tables I (x e) w) (K.incoming_eq I hw j)).trans
        (K.table_actual I (x e) (y j) w)))
  funext j
  have hv : C.eval I (mix D (x d) (y j)) 0 = C.eval I (mix D (x e) (y j)) 0 :=
    K.visible_of_past I hs j _ K.visible_output
  rwa [hc,hc,single_apply,single_apply,h,h] at hv

variable [Fintype J] [DecidableEq J] {f : BooleanFunction n}

theorem disputed_kraft (hc : C.Computes I (single f))
    (h : ∀ d j, f (mix D (x d) (y j)) = d j) :
    ∑ d, 2^(Fintype.card K.Cell - (K.disputed I x y d).card) ≤ 2^Fintype.card K.Cell :=
  SparseCode.disjoint_boxes (fun d => K.entry I (x d)) _ (K.conflict I x y hc h)

/-- The expected number of actual conditional divergences, counting
different incoming contexts on a port separately, is at least the
number of independent data bits. -/
theorem disputed_entropy (hc : C.Computes I (single f))
    (h : ∀ d j, f (mix D (x d) (y j)) = d j) :
    Fintype.card J*2^Fintype.card J ≤ ∑ d, (K.disputed I x y d).card := by
  have hx : Fintype.card (J → Bool) = 2^Fintype.card J := by simp
  simpa only [hx] using SparseCode.box_entropy (fun d => K.entry I (x d)) _
    (K.conflict I x y hc h) hx

omit [Fintype J] [DecidableEq J] in
lemma disputed_le (d : J → Bool) :
    (K.disputed I x y d).card ≤ ∑ w ∈ K.ambiguous I x y d, 2^(K.feedback w.val).card := by
  classical
  let S (w : ↥(K.ports true)) := (univ : Finset (↥(K.feedback w.val) → Bool))
  have hs : K.disputed I x y d ⊆ (K.ambiguous I x y d).sigma S := by
    intro a ha
    obtain ⟨e,j,hd,_⟩ := (K.mem_disputed I x y _ _).mp ha
    exact mem_sigma.mpr ⟨(K.mem_ambiguous I x y _ _).mpr ⟨e,j,hd⟩,mem_univ _⟩
  simpa [card_sigma,S] using card_le_card hs

theorem ambiguity_entropy (hc : C.Computes I (single f))
    (h : ∀ d j, f (mix D (x d) (y j)) = d j)
    {b : ℕ} (hb : ∀ w ∈ K.ports true, (K.feedback w).card ≤ b) :
    Fintype.card J*2^Fintype.card J ≤ 2^b * ∑ d, (K.ambiguous I x y d).card := by
  apply (K.disputed_entropy I x y hc h).trans
  rw [mul_sum]
  apply sum_le_sum
  intro d _
  apply (K.disputed_le I x y d).trans
  have ht (w) (_ : w ∈ K.ambiguous I x y d) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (hb w.val w.property)
  simpa only [sum_const,smul_eq_mul,Nat.mul_comm (K.ambiguous I x y d).card] using sum_le_sum ht

theorem ambiguity_row (hc : C.Computes I (single f))
    (h : ∀ d j, f (mix D (x d) (y j)) = d j)
    {b : ℕ} (hb : ∀ w ∈ K.ports true, (K.feedback w).card ≤ b) :
    ∃ d, Fintype.card J ≤ 2^b*(K.ambiguous I x y d).card := by
  obtain ⟨d,_,hd⟩ := exists_max_image univ (fun d => (K.ambiguous I x y d).card)
    (univ_nonempty (α := J → Bool))
  have hu : (∑ e, (K.ambiguous I x y e).card) ≤ 2^Fintype.card J*(K.ambiguous I x y d).card := by
    simpa using sum_le_sum hd
  refine ⟨d,Nat.le_of_mul_le_mul_right ?_ (show 0 < 2^Fintype.card J by positivity)⟩
  exact ((K.ambiguity_entropy I x y hc h hb).trans (Nat.mul_le_mul_left _ hu)).trans_eq (by ring)

end QGCT.Quantum.DAGCut
