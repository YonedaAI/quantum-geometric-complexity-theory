module

public import QGCT.Contextual.Marginal

/-!
# Gate charges for parity tests and selectors

The four-gate XOR bound includes all its intermediate wires. The
selector also costs four gates beyond its two data inputs, since the
control is a coordinate projection and hence free.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.SubmodPrice

variable {n b : ℕ} (p : SubmodPrice n b) (T : Pool n)

theorem gain_of_mem {f : BooleanFunction n} (hf : f ∈ T) : p.singleGain T f = 0 :=
  p.gain_zero (Set.singleton_subset_iff.mpr hf)

theorem gain_coord (j : Fin n) : p.singleGain T (fun x => x j) = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact (p.gain_mono T (Set.singleton_subset_iff.mpr (show (fun x => x j) ∈ inputs n from
    ⟨j,rfl⟩))).trans (p.gain_free T).le

theorem gate_on {S : Pool n} (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n)
    (hv : ∀ j, v j ∈ S) :
    p.singleGain T (applyGate o v) ≤ p.gain T S + b := by
  have hu := p.step (T ∪ S) o v (fun i => Or.inr (hv i))
  have hm : p.value (insert (applyGate o v) T) ≤ p.value (insert (applyGate o v) (T ∪ S)) :=
    p.mono (Set.insert_subset_insert Set.subset_union_left)
  have h₁ := p.gain_insert T (applyGate o v)
  have h₂ := p.gain_eq T S
  omega

theorem gain_const (x : Bool) : p.singleGain T (fun _ => x) ≤ b := by
  have h := p.gate_on T (S := ∅) (.const x) Fin.elim0 fun i => Fin.elim0 i
  rw [p.gain_zero (Set.empty_subset T), zero_add] at h
  exact h

theorem gain_not (f : BooleanFunction n) :
    p.singleGain T (fun x => !f x) ≤ p.singleGain T f + b :=
  p.gate_on T (S := {f}) .not (fun _ => f) (fun _ => rfl)

theorem gain_binary (f g : BooleanFunction n) (o : Op)
    (v : Fin (signature.Arity o) → BooleanFunction n) (hv : ∀ i, v i = f ∨ v i = g) :
    p.singleGain T (applyGate o v) ≤ p.singleGain T f + p.singleGain T g + b :=
  (p.gate_on T (S := {f} ∪ {g}) o v hv).trans
    (Nat.add_le_add_right (p.gain_union T {f} {g}) _)

theorem gain_and (f g : BooleanFunction n) :
    p.singleGain T (fun x => f x && g x) ≤ p.singleGain T f + p.singleGain T g + b :=
  p.gain_binary T f g .and (fun i => if i = 0 then f else g) (fun _ => by split <;> simp)

theorem gain_or (f g : BooleanFunction n) :
    p.singleGain T (fun x => f x || g x) ≤ p.singleGain T f + p.singleGain T g + b :=
  p.gain_binary T f g .or (fun i => if i = 0 then f else g) (fun _ => by split <;> simp)

/-- Both occurrences of each operand are paid only once. -/
theorem gain_xor (f g : BooleanFunction n) :
    p.singleGain T (fun x => f x ^^ g x) ≤ p.singleGain T f + p.singleGain T g + 4*b := by
  let U : Pool n := {f} ∪ {g}
  let V := T ∪ U
  let l := fun x => f x && g x
  let r := fun x => f x || g x
  let w := fun x => !l x
  have hf := p.gain_of_mem V (f := f) (Or.inr (Or.inl rfl))
  have hg := p.gain_of_mem V (f := g) (Or.inr (Or.inr rfl))
  have hl : p.singleGain V l ≤ b := by simpa [hf,hg] using p.gain_and V f g
  have hr : p.singleGain V r ≤ b := by simpa [hf,hg] using p.gain_or V f g
  have hw : p.singleGain V w ≤ p.singleGain V l + b := p.gain_not V l
  have eq : (fun x => f x ^^ g x) = fun x => r x && w x := by
    funext x
    unfold r w l
    cases f x <;> cases g x <;> rfl
  rw [eq]
  let y := fun x => r x && w x
  have hu : p.gain T U ≤ p.singleGain T f + p.singleGain T g := p.gain_union T {f} {g}
  have ht : p.singleGain T y ≤ p.gain T U + p.singleGain V y :=
    (p.gain_mono T (Set.subset_union_right (s := U))).trans (p.gain_chain T U {y}).le
  have hv : p.singleGain V y ≤ p.singleGain V r + p.singleGain V w + b := p.gain_and V _ _
  change p.singleGain T y ≤ _
  omega

theorem gain_mux (j : Fin n) (f g : BooleanFunction n) :
    p.singleGain T (fun x => if x j then f x else g x) ≤
      p.singleGain T f + p.singleGain T g + 4*b := by
  let u : BooleanFunction n := fun x => x j
  let v : BooleanFunction n := fun x => !x j
  have hu : p.singleGain T u = 0 := p.gain_coord T j
  have hv : p.singleGain T v ≤ p.singleGain T u + b := p.gain_not T u
  have eq : (fun x : BitString n => if x j then f x else g x) =
      fun x => (u x && f x) || (v x && g x) := by
    funext x
    unfold u v
    cases x j <;> simp
  rw [eq]
  have h := p.gain_or T (fun x => u x && f x) (fun x => v x && g x)
  exact h.trans (by have := p.gain_and T u f; have := p.gain_and T v g; omega)

end QGCT.SubmodPrice
