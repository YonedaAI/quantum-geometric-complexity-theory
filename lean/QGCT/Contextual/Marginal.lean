module

public import QGCT.Contextual.Planes
public import QGCT.Submodular.Gates

/-!
# Conditioning and Boolean postprocessing

The charge for all postprocessings of a fixed number of wires is a
constant times the gate budget. The constant is the exact cost of
making the whole finite table space available at that arity. It does
not depend on the original input length.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset
open QGCT.Contextual

namespace QGCT.SubmodPrice

variable {b n d : ℕ} (p : SubmodPrice n b)

def gain (t u : Pool n) := p.value (t ∪ u) - p.value t

def singleGain (t : Pool n) (f : BooleanFunction n) := p.gain t {f}

theorem gain_eq (t u : Pool n) : p.value t + p.gain t u = p.value (t ∪ u) :=
  Nat.add_sub_of_le (p.mono Set.subset_union_left)

theorem gain_mono (t : Pool n) : Monotone (p.gain t) := by
  intro u v h
  exact Nat.sub_le_sub_right (p.mono (Set.union_subset_union_right t h)) _

theorem gain_zero {s t : Pool n} (hs : s ⊆ t) : p.gain t s = 0 := by
  rw [gain, Set.union_eq_self_of_subset_right hs, Nat.sub_self]

theorem gain_decrease {s t : Pool n} (h : s ⊆ t) (u : Pool n) :
    p.gain t u ≤ p.gain s u := by
  have h₁ := p.submod t (s ∪ u)
  have h₂ : p.value s ≤ p.value (t ∩ (s ∪ u)) :=
    p.mono (Set.subset_inter h Set.subset_union_left)
  rw [← Set.union_assoc, Set.union_eq_self_of_subset_right h] at h₁
  have h₃ := p.gain_eq t u
  have h₄ := p.gain_eq s u
  omega

theorem gain_chain (t u v : Pool n) :
    p.gain t (u ∪ v) = p.gain t u + p.gain (t ∪ u) v := by
  have h₁ := p.gain_eq t (u ∪ v)
  have h₂ := p.gain_eq t u
  have h₃ := p.gain_eq (t ∪ u) v
  rw [Set.union_assoc] at h₃
  omega

theorem gain_union (t u v : Pool n) :
    p.gain t (u ∪ v) ≤ p.gain t u + p.gain t v := by
  rw [gain_chain]
  exact Nat.add_le_add_left (p.gain_decrease Set.subset_union_left v) _

theorem gain_free (t : Pool n) : p.gain t (inputs n) = 0 := by
  have hu := p.gain_decrease (Set.empty_subset t) (inputs n)
  simpa only [gain, Set.empty_union, p.free, Nat.zero_sub, Nat.le_zero] using hu

theorem gain_insert (t : Pool n) (f : BooleanFunction n) :
    p.value t + p.singleGain t f = p.value (insert f t) := by
  simpa [Set.union_comm t, singleGain] using p.gain_eq t {f}

theorem gain_wires {I : Type*} (t : Pool n) (v : I → BooleanFunction n)
    (s : Finset I) {r : ℕ} (h : ∀ i ∈ s, p.singleGain t (v i) ≤ r) :
    p.gain t (v '' (↑s : Set I)) ≤ s.card * r := by
  induction s using Finset.induction_on with
  | empty => simp [gain]
  | @insert x s hx ih =>
    rw [coe_insert, Set.image_insert_eq, card_insert_of_notMem hx, Nat.succ_mul]
    have he := p.gain_union t (v '' (↑s : Set I)) {v x}
    rw [Set.union_comm _ {v x}, Set.singleton_union] at he
    exact he.trans (Nat.add_le_add (ih fun i hi => h i (mem_insert_of_mem hi))
      (h x (mem_insert_self _ _)))

/-- Substitution maps the free d-input price to the conditioned price
on the original variables. -/
def substitute (t : Pool n) (z : BitString n → BitString d) (hz : ∀ i, wire z i ∈ t) :
    SubmodPrice d b where
  value s := p.gain t ((fun g => g ∘ z) '' s)
  mono _ _ hs := p.gain_mono t (Set.image_mono hs)
  free := by
    apply p.gain_zero
    rintro _ ⟨_, ⟨i,rfl⟩, rfl⟩
    exact hz i
  submod s u := by
    let f := fun g : BooleanFunction d => g ∘ z
    have h := p.submod (t ∪ f '' s) (t ∪ f '' u)
    have he : (t ∪ f '' s) ∪ (t ∪ f '' u) = t ∪ f '' (s ∪ u) := by
      rw [Set.image_union]
      ext
      simp only [Set.mem_union]
      tauto
    have hi : t ∪ f '' (s ∩ u) ⊆ (t ∪ f '' s) ∩ (t ∪ f '' u) :=
      Set.subset_inter (Set.union_subset_union_right _ (Set.image_mono Set.inter_subset_left))
        (Set.union_subset_union_right _ (Set.image_mono Set.inter_subset_right))
    rw [he] at h
    have hu := (Nat.add_le_add_left (p.mono hi) _).trans h
    rw [← p.gain_eq, ← p.gain_eq, ← p.gain_eq, ← p.gain_eq] at hu
    change p.gain t (f '' (s ∪ u)) + p.gain t (f '' (s ∩ u)) ≤
      p.gain t (f '' s) + p.gain t (f '' u)
    omega
  step s o v hv := by
    let f := fun g : BooleanFunction d => g ∘ z
    have h := p.step (t ∪ f '' s) o (fun i => f (v i))
      (fun i => Or.inr (Set.mem_image_of_mem f (hv i)))
    change p.gain t (f '' (insert (applyGate o v) s)) ≤ p.gain t (f '' s) + b
    rw [gain, gain, Set.image_insert_eq, Set.union_insert]
    change p.value (insert (applyGate o (fun i => f (v i))) (t ∪ f '' s)) - p.value t ≤ _
    omega

theorem post_bound (t : Pool n) (z : BitString n → BitString d) (hz : ∀ i, wire z i ∈ t) :
    p.gain t (post z) ≤ poolCost (n := d) Set.univ * b := by
  have hu := (p.substitute t z hz).value_le Set.univ
  simpa only [substitute, Set.image_univ, post, optimalPrice] using hu

end QGCT.SubmodPrice
