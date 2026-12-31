module

public import QGCT.Batch.Derivation

/-!
# A coverage certificate for reusable internal computations

For each internal function, fix a context and a finite set of gate outputs
sufficient to derive that function from its context. Contexts are allowed
to have cycles. We close the sets of gate outputs along the context graph
and replace any insufficient support by the full set. This fallback is
compatible with every use of the context, since an insufficient parent
already contributes the full set.

The output function has no prescribed context. Any of its one-gate
decompositions is admissible. Capping the coverage price at its ordinary
circuit cost makes this possible.
-/

@[expose] public section

noncomputable section

namespace QGCT.Batch

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {n d : ℕ} {t : BooleanFunction n}

structure Template (t : BooleanFunction n) (d : ℕ) where
  deps : BooleanFunction n → Pool n
  work : BooleanFunction n → Pool n
  free : ∀ x ∈ inputs n, deps x = ∅ ∧ work x = ∅
  valid : ∀ x, x ≠ t → Derives (deps x) (work x) x
  small : ∀ x, x ≠ t → (work x).ncard ≤ d

namespace Template

variable (H : Template t d) {x y : BooleanFunction n} {S T : Pool n}

inductive Link : BooleanFunction n → BooleanFunction n → Prop where
  | own {u v} (hv : v ∈ H.work u) : Link u v
  | follow {u v w} (hv : v ∈ H.deps u) (h : Link v w) : Link u w

def raw (x : BooleanFunction n) : Pool n := {z | H.Link x z}

def history (x : BooleanFunction n) : Pool n :=
  if Derives ∅ (H.raw x) x then H.raw x else Set.univ

def shadow (S : Pool n) : Pool n := {z | ∃ x ∈ S, z ∈ H.history x}

theorem work_subset (x : BooleanFunction n) : H.work x ⊆ H.raw x :=
  fun _ hz => .own hz

theorem deps_subset (h : y ∈ H.deps x) : H.raw y ⊆ H.raw x :=
  fun _ hz => .follow h hz

theorem raw_subset (x : BooleanFunction n) : H.raw x ⊆ H.history x := by
  unfold history
  split
  · exact Set.Subset.rfl
  exact Set.subset_univ _

theorem history_derives (x : BooleanFunction n) : Derives ∅ (H.history x) x := by
  unfold history
  split
  · assumption
  exact Derives.univ _

theorem history_free (h : x ∈ inputs n) : H.history x = ∅ := by
  rw [history, ite_eq_left (Derives.input h)]
  apply Set.eq_empty_of_forall_notMem
  intro z hz
  have he := H.free x h
  cases hz with
  | own hu => rw [he.2] at hu; exact hu
  | follow hu _ => rw [he.1] at hu; exact hu

theorem history_subset (h : x ∈ S) : H.history x ⊆ H.shadow S :=
  fun _ hz => ⟨x, h, hz⟩

theorem shadow_derives (h : x ∈ S) : Derives ∅ (H.shadow S) x :=
  (H.history_derives _).mono (H.history_subset h)

theorem shadow_mono : Monotone H.shadow := by
  rintro A B h z ⟨a, ha, hz⟩
  exact ⟨a, h ha, hz⟩

theorem shadow_union (S T : Pool n) : H.shadow (S ∪ T) = H.shadow S ∪ H.shadow T := by
  ext z
  simp only [shadow, Set.mem_ofPred_eq, Set.mem_union]
  grind

theorem shadow_singleton (x : BooleanFunction n) : H.shadow {x} = H.history x := by
  ext z
  simp [shadow]

theorem shadow_insert (x : BooleanFunction n) (S : Pool n) :
    H.shadow (insert x S) = H.history x ∪ H.shadow S := by
  rw [← Set.singleton_union, shadow_union, shadow_singleton]

/-- The fallback for a cycle is harmless. Whenever a raw parent support
fails, the whole shadow of the available pool is already universal. -/
theorem history_step (hx : x ≠ t) (h : H.deps x ⊆ S) :
    H.history x ⊆ H.work x ∪ H.shadow S := by
  by_cases hv : ∀ y ∈ H.deps x, Derives ∅ (H.raw y) y
  · have hu := (H.valid x hx).substitute (H.work_subset x)
      (fun y hy => (hv y hy).mono (H.deps_subset hy))
    rw [history, ite_eq_left hu]
    intro z hz
    cases hz with
    | own ht => exact Or.inl ht
    | follow hy ht => exact Or.inr (H.history_subset (h hy) (H.raw_subset _ ht))
  · push Not at hv
    obtain ⟨y, hy, he⟩ := hv
    have hu := H.history_subset (h hy)
    rw [history, ite_eq_right he] at hu
    exact fun z _ => Or.inr (hu (Set.mem_univ z))

/-- Truncated coverage price, specific to the target and template. -/
def value (S : Pool n) : ℕ := min (poolCost {t}) (H.shadow S).ncard

theorem value_mono : Monotone H.value := by
  intro S T h
  exact min_le_min le_rfl (Set.ncard_le_ncard (H.shadow_mono h))

theorem value_square (S T : Pool n) :
    H.value (S ∪ T) + H.value (S ∩ T) ≤ H.value S + H.value T := by
  have hi : H.shadow (S ∩ T) ⊆ H.shadow S ∩ H.shadow T :=
    Set.subset_inter (H.shadow_mono Set.inter_subset_left) (H.shadow_mono Set.inter_subset_right)
  have h₁ := Set.ncard_le_ncard hi
  have h₂ := Set.ncard_union_add_ncard_inter (H.shadow S) (H.shadow T)
  have h₃ := Set.ncard_le_ncard (H.shadow_mono (show S ∩ T ⊆ S from Set.inter_subset_left))
  have h₄ := Set.ncard_le_ncard (H.shadow_mono (show S ∩ T ⊆ T from Set.inter_subset_right))
  unfold value
  rw [shadow_union]
  omega

theorem value_free : H.value (inputs n) = 0 := by
  have he : H.shadow (inputs n) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro _ ⟨x, hx, h⟩
    rw [H.history_free hx] at h
    exact h
  simp [value, he]

theorem value_target : H.value {t} = poolCost {t} :=
  min_eq_left (H.shadow_derives (show t ∈ ({t} : Pool n) from rfl)).poolCost_le

theorem value_internal (hx : x ≠ t) (h : H.deps x ⊆ S) :
    H.value (insert x S) ≤ H.value S + d := by
  have ht := Set.ncard_le_ncard (Set.union_subset (H.history_step hx h)
    (show H.shadow S ⊆ H.work x ∪ H.shadow S from Set.subset_union_right))
  have hu := Set.ncard_union_le (H.work x) (H.shadow S)
  have he := H.small x hx
  unfold value
  rw [shadow_insert]
  omega

/-- The final target can use any decomposition present at this particular
move. It need not agree with a gate used in any other pool. -/
theorem value_output (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n)
    (hv : ∀ i, v i ∈ S) (he : applyGate o v = t) :
    H.value (insert t S) ≤ H.value S + 1 := by
  have hm : Derives ∅ (insert t (H.shadow S)) (applyGate o v) :=
    Derives.gate o v (he.symm ▸ Set.mem_insert _ _)
      (fun i => (H.shadow_derives (hv i)).mono (Set.subset_insert _ _))
  rw [he] at hm
  have hu := hm.poolCost_le.trans (Set.ncard_insert_le _ _)
  unfold value
  omega

end Template

end QGCT.Batch
