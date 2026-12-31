module

public import QGCT.Quantum.BasinPartners

/-!
# Paying for narrow blocks by discarding their last gate

Pin the users of the final gate and remove it. This yields a full
payment unless two local charges coincide at the previously counted
boundary obstruction. Select a maximal compatible family.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Basin

open QGCT.BooleanSemantics QGCT.Quantum.Switch

variable {m k t : ℕ} {C : Circuit signature (m*m) 1} {i j : Fin (m*m)}
  {g h r p q : Fin C.size} {P B : Finset (Fin C.size)}
  {A : Finset (Gain C (arcInputs m))}

open scoped Classical

open QGCT.Quantum.Frontier QGCT.Quantum.Ports QGCT.Quantum.Reclaim
open QGCT.Quantum.Pivotal (available)

open QGCT.Quantum.Promised (omitted Tags)
open QGCT.Quantum.Pivotal (crowded duplicate)

variable {w : Wire (m*m) C.size}
variable (f : Rigid A) (hm : 30 ≤ m)
  (hc : C.Computes interpretation (single (directedHamiltonian m)))


open QGCT.Quantum.Escape

open QGCT.Quantum.PinCut

open QGCT.Quantum.Tripod (inner)

variable {y z d s a b : Fin C.size} {l u : Fin (m*m)}
variable (ht : 2*(k+1)^t+2 < m)

open QGCT.Quantum.Tripod (Preset Redundant Bypass Further Pruned preset_input open_layer
  safe_layer Pointer distinct obstacles Points stubs obstacle_count)

namespace Fan

variable (D : Fan A k t y) {v v' v'' : ↥(users C y)}

def gates := insert y (users C y ∪ univ.image D.alt ∪ univ.image D.succ)

def labels := univ.image D.label

lemma inputs : D.labels.card = (users C y).card := by
  rw [labels,card_image_of_injective _ D.injective,card_univ,Fintype.card_coe]

lemma outputs (f : Rigid A) (h : D.Clear) : D.gates.card = 3*D.labels.card+1 := by
  have h₁ : Disjoint (users C y) (univ.image D.alt) := by
    apply disjoint_right.mpr
    intro g hg
    obtain ⟨v,_,rfl⟩ := mem_image.mp hg
    exact D.alt_user v
  have h₂ : Disjoint (users C y ∪ univ.image D.alt) (univ.image D.succ) := by
    apply disjoint_right.mpr
    intro g hg he
    obtain ⟨v,_,rfl⟩ := mem_image.mp hg
    rcases mem_union.mp he with he|he
    · exact D.succ_free f v (reserved_user D.mem (mem_users.mp he))
    obtain ⟨u,_,e⟩ := mem_image.mp he
    exact D.alt_succ h u v e
  have hn : y ∉ users C y ∪ univ.image D.alt ∪ univ.image D.succ := by
    simp only [mem_union,mem_image,mem_univ,true_and,not_or,not_exists]
    exact ⟨⟨fun e => (before (mem_users.mp e)).ne rfl,D.alt_ne f⟩,fun u => (D.later u).ne.symm⟩
  rw [gates,card_insert_of_notMem hn,card_union_of_disjoint h₂,card_union_of_disjoint h₁,
    card_image_of_injective _ (D.different f),card_image_of_injective _ (D.alt_inj f),
    card_univ,Fintype.card_coe,D.inputs]
  omega

lemma terminal_mem : y ∈ D.gates := mem_insert_self _ _
lemma user_mem (v : ↥(users C y)) : v.val ∈ D.gates :=
  mem_insert_of_mem (mem_union_left _ (mem_union_left _ v.property))

lemma succ_mem (v) : D.succ v ∈ D.gates :=
  mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ (mem_univ v)))

lemma alt_mem (v) : D.alt v ∈ D.gates :=
  mem_insert_of_mem (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ v))))

lemma mate_mem (v) : D.mate v ∈ D.gates :=
  mem_insert_of_mem (mem_union_left _ (mem_union_right _ (D.mate_present v)))

lemma all_readers (hi : i ∈ D.labels) (e : Reads C i g) : g ∈ D.gates := by
  obtain ⟨v,_,rfl⟩ := mem_image.mp hi
  rcases (D.arm v).pair (D.reads v) (D.ne v) e with h|h
  · exact h.symm ▸ D.user_mem v
  exact h.symm ▸ D.mate_mem v

lemma cases_gates (hg : g ∈ D.gates) :
    g = y ∨ g ∈ users C y ∨ (∃ v, D.alt v = g) ∨ (∃ v, D.succ v = g) := by
  simpa only [gates,mem_insert,mem_union,mem_image,mem_univ,true_and,or_assoc] using hg

lemma gates_open (f : Rigid A) (hg : g ∈ D.gates) : OpenGate A g := by
  rcases D.cases_gates hg with rfl|h|⟨v,rfl⟩|⟨v,rfl⟩
  · exact open_layer (in_layer (in_block D.mem))
  · exact Reclaim.clear f (reserved_user D.mem (mem_users.mp h))
  · exact D.alt_open v
  exact D.succ_open v

lemma gates_claim (hg : g ∈ D.gates) : Claim A k t y g := by
  rcases D.cases_gates hg with rfl|h|⟨v,rfl⟩|⟨v,rfl⟩
  · exact Or.inl (Or.inl (in_block D.mem))
  · exact user_claim (mem_users.mp h)
  · exact D.alt_claim v
  exact D.succ_claim v

def bits : BitString (m*m) := Function.extend D.label (fun v => bit C v.val) (fun _ => false)

lemma preset (v) :
    Preset C D.bits D.labels (.input (D.label v)) (bit C v.val) :=
  preset_input _ (mem_image_of_mem _ (mem_univ _)) (D.injective.extend_apply _ _ _)

lemma force (v : ↥(users C y)) : Preset C D.bits D.labels (.gate v.val) (bit C v.val) :=
  (D.preset v).force (D.user_open v).binary (D.raw v)

lemma pair_mate (ne : v ≠ v') (e : D.mate v = D.mate v') :
    Pair C (D.mate v) (.input (D.label v)) (.input (D.label v')) :=
  (D.mate_open v).binary.both (D.reads v) (e.symm ▸ D.reads v')
    (fun h => ne (D.injective (Wire.input.inj h)))

lemma fixed_mate (h : D.Repeated v) :
    ∃ c, Preset C D.bits D.labels (.gate (D.mate v)) c := by
  obtain ⟨_,v',ne,e⟩ := h
  exact ⟨_,(D.preset v).pair (D.preset v') (D.pair_mate ne e)⟩


lemma saved (hg : g ∈ D.gates) (hn : g ≠ y) :
    Redundant C D.bits D.labels g := by
  rcases D.cases_gates hg with h|h|⟨v,rfl⟩|⟨v,rfl⟩
  · exact (hn h).elim
  · let v : ↥(users C y) := ⟨g,h⟩
    exact (D.preset v).saved (D.raw v)
  · by_cases e : D.Repeated v
    · obtain ⟨c,hc⟩ := D.fixed_mate e
      exact hc.saved (D.replacement e).2
    rw [alt,dite_eq_right e]
    exact (D.preset v).saved (D.reads v)
  exact (D.force v).saved (D.sends v)

end Fan

include f hc ht

theorem Fan.pays (D : Fan A k t y) (h : D.Clear) : y ∈ payable A k t := by
  refine mem_filter.mpr ⟨D.mem,⟨⟨y,D.labels,D.bits,D.gates,{y},?_,
    D.outputs f h,?_,?_,?_,fun _ => D.gates_open f,fun _ => D.gates_claim,
    singleton_subset_iff.mpr D.terminal_mem,?_,?_⟩,rfl⟩⟩
  · rw [D.inputs]
    exact user_bound f hc ht D.mem D.narrow
  · intro i hi
    obtain ⟨v,_,rfl⟩ := mem_image.mp hi
    exact (D.arm v).free
  · intro i hi
    obtain ⟨v,_,rfl⟩ := mem_image.mp hi
    exact ⟨v.val,D.raw v⟩
  · exact fun _ hi _ => D.all_readers hi
  · intro g hg r er
    rw [mem_singleton.mp hg] at er
    let v : ↥(users C y) := ⟨r,mem_users.mpr er⟩
    exact ⟨D.user_mem v,_,D.force v⟩
  intro g hg hn
  exact D.saved hg (mt mem_singleton.mpr hn)

theorem unpaid (hy : y ∈ terminals A k t) (hn : y ∉ payable A k t) :
    ∃ w ∈ obstacles A, Points C y w := by
  have hx : (external A k t y).card ≤ 1 :=
    le_of_not_gt fun h => hn (fanout f hc ht hy h)
  obtain ⟨D⟩ := fan f hy hx
  exact D.failed fun e => hn (D.pays f hc ht e)

theorem cover :
    ∃ S : Finset (Payment A k t), Batch S ∧
      (terminals A k t).card ≤ 39*S.card+4*(extra A).card+(stubs A).card := by
  obtain ⟨S,D,hS⟩ := pack f hc ht
  have h : (terminals A k t \ payable A k t).card ≤ (stubs A).card+(extra A).card :=
    obstacle_count fun y hy => unpaid f hc ht (mem_sdiff.mp hy).1 (mem_sdiff.mp hy).2
  have hp : (terminals A k t).card ≤ (terminals A k t \ payable A k t).card+
      (payable A k t).card := card_le_card_sdiff_add_card
  exact ⟨S,D,by omega⟩


end QGCT.Quantum.Basin
