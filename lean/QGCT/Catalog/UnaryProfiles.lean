module

public import QGCT.Catalog.UnaryEndpoints

/-!
# Complete classification of singleton profiles for ordinary legal prices

Coordinatewise circuit bounds and one inequality per complementation
are necessary and sufficient. A witnessing price can equal true cost on
every request containing the input wires, in arity at least two.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Unary

open Sparse

variable {S T : Pool m} {f g : BooleanFunction m} {v : BooleanFunction m → ℕ}

structure Admissible (v : BooleanFunction m → ℕ) : Prop where
  le (f : BooleanFunction m) : v f ≤ complexity interpretation (single f)
  complement (f : BooleanFunction m) : v (neg f) ≤ v f + 1

theorem Admissible.of_price (p : Price m) : Admissible (fun f => p.value {f}) where
  le := p.circuit_bound
  complement f := (p.mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))).trans
    (one_step p (Set.mem_singleton f) (cone_neg f))

theorem constant_cost (b : Bool) :
    complexity interpretation (single (fun _ : BitString m => b)) ≤ 1 := by
  rw [← optimalPrice_singleton]
  have h := (optimalPrice m).step (inputs m) (.const b) Fin.elim0 (fun i => Fin.elim0 i)
  rw [(optimalPrice m).free] at h
  exact ((optimalPrice m).mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))).trans h

theorem Admissible.cone_le (a : Admissible v) (hg : g ∈ cone f) :
    v g ≤ v f + 1 := by
  rcases cone_cases hg with rfl|rfl|⟨b,rfl⟩
  · exact Nat.le_succ _
  · exact a.complement f
  exact ((a.le _).trans (constant_cost b)).trans (Nat.le_add_left _ _)

def score (v : BooleanFunction m → ℕ) (S : Pool m) := S.toFinset.sup v

theorem score_ge (v : BooleanFunction m → ℕ) (hf : f ∈ S) : v f ≤ score v S :=
  Finset.le_sup (f := v) (Set.mem_toFinset.mpr hf)

theorem score_le (h : ∀ f ∈ S, v f ≤ k) : score v S ≤ k :=
  Finset.sup_le (fun f hf => h f (Set.mem_toFinset.mp hf))

theorem score_local (a : Admissible v) : Local (score v) where
  le S := (score_le fun f hf => (a.le f).trans (height_ge (S := S) hf)).trans (height_cost S)
  mono _ _ h := score_le fun _ hu => score_ge _ (h hu)
  step S hs o w hw := by
    apply score_le
    rintro f (rfl|hf)
    · rcases S.eq_empty_or_nonempty with he|hn
      · have h := (a.le _).trans ((height_ge (Set.mem_insert _ _)).trans
          (step_height hs o w hw))
        rw [he] at h ⊢
        simpa [height,score] using h
      obtain ⟨u,hu,hc⟩ := hs.anchor hn
      exact (a.cone_le (cone_step o w (fun i => hc (hw i)))).trans
        (Nat.add_le_add_right (score_ge _ hu) _)
    exact (score_ge _ hf).trans (Nat.le_succ _)

def realize (a : Admissible v) : Price m := blend (score_local a)

theorem realize_value (a : Admissible v) (f : BooleanFunction m) :
    (realize a).value {f} = v f := by
  rw [realize,inside _ (simple_singleton f)]
  simp [score]

theorem profile_iff (v : BooleanFunction m → ℕ) :
    (∃ p : Price m, ∀ f, p.value {f} = v f) ↔ Admissible v := by
  constructor
  · rintro ⟨p,hp⟩
    rw [← funext hp]
    exact Admissible.of_price p
  exact fun h => ⟨_,realize_value h⟩

theorem inputs_not_simple (hm : 2 ≤ m) : ¬ Simple (inputs m) := by
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  have hij : i ≠ j := by intro h; have := congrArg Fin.val h; simp [i,j] at this
  rintro ⟨f,hf⟩
  have hi : (fun x => x i) ∈ cone f := hf ⟨i,rfl⟩
  have hj : (fun x => x j) ∈ cone f := hf ⟨j,rfl⟩
  have hn : ¬Constant (fun x : BitString m => x i) := by
    rintro ⟨b,h⟩
    have h₀ := congrFun h (fun _ => false)
    have h₁ := congrFun h (fun _ => true)
    exact Bool.false_ne_true (h₀.trans h₁.symm)
  obtain ⟨a,ha⟩ := cone_trans hj (cone_reverse hi hn)
  have h₀ := congrFun ha (fun _ => false)
  have h₁ := congrFun ha (fun u => decide (u = j))
  simp [hij] at h₀ h₁
  simp [h₀] at h₁

theorem unchanged (hm : 2 ≤ m) {h : Pool m → ℕ} (a : Local h) (hs : inputs m ⊆ S) :
    (blend a).value S = poolCost S :=
  outside a (fun hu => inputs_not_simple hm (hu.down hs))

theorem programs (hm : 2 ≤ m) {h : Pool m → ℕ} (a : Local h)
    (P : Program signature m k) :
    (blend a).value (available interpretation P) = poolCost (available interpretation P) :=
  unchanged hm a (inputs_subset_available _)

theorem profile_with_programs (hm : 2 ≤ m) (v : BooleanFunction m → ℕ) :
    (∃ p : Price m, (∀ f, p.value {f} = v f) ∧
      ∀ S, inputs m ⊆ S → p.value S = poolCost S) ↔ Admissible v := by
  constructor
  · rintro ⟨p,h,_⟩
    exact (profile_iff _).mp ⟨p,h⟩
  exact fun h => ⟨_,realize_value h,fun _ hs => unchanged hm _ hs⟩

end Unary

end QGCT.Catalog
