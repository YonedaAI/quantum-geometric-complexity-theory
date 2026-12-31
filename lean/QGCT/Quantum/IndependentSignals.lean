module

public import QGCT.Quantum.UniversalIndex
public import QGCT.Quantum.ChainCapacity

/-!
# Independent assignments on early second gates

Choose a small set of early chains and query their raw inputs using
only variables whose second gates are later. The signals on the chosen
second gates determine all the input bits and do not depend on the query.
There are equally many signals and bits, so every signal pattern occurs.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean

namespace QGCT.Quantum.Components.Chains

variable {n k t : ℕ} {C : Circuit signature n 1} {E : Finset (Fin n)} {f : BooleanFunction n}
  (R : Chains C E)

def starts (P : Finset ↥E) : Set (Wire n C.size) :=
  {w | ∃ i ∈ P, w = .input i.val ∨ w = .gate (R.first i)}

lemma starts_exit {P : Finset ↥E} {p : C.Slot} (hp : C.slotWire p ∈ R.starts P)
    (ho : Wire.gate p.1 ∉ R.starts P) :
    ∃ i ∈ P, p.1 = R.second i := by
  obtain ⟨i,hi,h | h⟩ := hp
  · exact (ho ⟨i,hi,Or.inr (congrArg Wire.gate (R.sole i p h))⟩).elim
  · exact ⟨i,hi,R.gateSole i p h⟩

lemma output_outside (hn : C.NoDeadGates) (P : Finset ↥E) : C.outputs 0 ∉ R.starts P := by
  rintro ⟨i,_,h | h⟩ <;>
    have hr := output_rank hn (R.second i) <;> have h' := R.progression i <;>
    rw [h] at hr <;> simp only [Wire.rank] at hr <;> omega

lemma changed {P : Finset ↥E} {x y : BitString n}
    (hxy : ∀ e, (∀ i ∈ P, i.val ≠ e) → x e = y e)
    {w : Wire n C.size} (hw : w ∉ R.starts P) (h : traceAt C x w ≠ traceAt C y w) :
    ∃ i ∈ P, (Wire.gate (R.second i) : Wire n C.size).rank ≤ w.rank ∧
      traceAt C x (.gate (R.second i)) ≠ traceAt C y (.gate (R.second i)) := by
  have hu (e) (he : x e ≠ y e) : Wire.input e ∈ R.starts P := by
    by_contra hi
    exact he (hxy e (fun i h h' => hi ⟨i,h,Or.inl (congrArg Wire.input h'.symm)⟩))
  obtain ⟨p,hp,ho,hr,he⟩ := escape C _ hu w hw h
  obtain ⟨i,hi,hg⟩ := R.starts_exit hp ho
  rw [hg] at hr he
  exact ⟨i,hi,hr,he⟩

/-- Realize any two different words on the selected second gates
by two inputs with opposite output, while respecting the masks. -/
theorem independent (hn : C.NoDeadGates) (hc : C.Computes interpretation (single f))
    (hf : Resilient f E 1) (ht : Access.Testable f E k t)
    {P : Finset ↥E} (hP : P ⊆ R.early t) (hp : P.card ≤ k)
    {S : Finset (Fin n)} (hs : ∀ i ∈ P, i.val ∉ S) (hS : S.card ≤ k)
    (z : BitString n) (v v' : ↥P → Bool) (hv : v ≠ v') :
    ∃ x y : BitString n, f x ≠ f y ∧ (∀ e, (∀ i ∈ P, i.val ≠ e) → x e = y e) ∧
      (∀ e ∈ S, x e = z e) ∧ (∀ e ∈ S, y e = z e) ∧
      (∀ j : ↥P, traceAt C x (.gate (R.second j.val)) = v j) ∧
      (∀ j : ↥P, traceAt C y (.gate (R.second j.val)) = v' j) := by
  classical
  obtain ⟨j,_⟩ := Function.ne_iff.mp hv
  obtain ⟨l,hl,hmax⟩ := exists_max_image P R.second ⟨j.val,j.property⟩
  let L := (R.after l).image Subtype.val
  have hL : L ⊆ E := by
    intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact i.property
  have hcard : t < L.card := by
    rw [show L = (R.after l).image Subtype.val from rfl,
      card_image_of_injective _ Subtype.val_injective]
    exact (mem_filter.mp (hP hl)).2
  obtain ⟨T⟩ := ht (fun i : ↥P => i.val.val) (fun _ _ h => Subtype.ext (Subtype.ext h))
    (fun i => i.val.property) (by simpa using hp) L hL hcard S
    (fun i => hs i.val i.property) hS z
  let word (d : ↥P → Bool) (i : ↥P) := traceAt C (T.input d j) (.gate (R.second i.val))
  have before (d : ↥P → Bool) (a i : ↥P) :
      traceAt C (T.input d a) (.gate (R.second i.val)) = word d i := by
    have hxy (e) (h : ∀ r ∈ R.after l, r.val ≠ e) : T.input d a e = T.input d j e := by
      apply T.address
      intro he
      obtain ⟨r,hr,he⟩ := mem_image.mp he
      exact h r hr he
    have hout : Wire.gate (R.second i.val) ∉ R.starts (R.after l) := by
      rintro ⟨r,_,he | he⟩
      · contradiction
      · exact R.distinct_levels hn hc hf _ _ (Wire.gate.inj he)
    by_contra h
    obtain ⟨r,hr,hr',_⟩ := R.changed hxy hout h
    have hlr := (mem_filter.mp hr).2
    have hi := hmax i.val i.property
    simp only [Wire.rank] at hr'
    omega
  have inj : Function.Injective word := by
    intro d e he
    funext a
    rw [← T.reads d a,← T.reads e a]
    by_contra h
    have hxy (p) (h : ∀ r ∈ P, r.val ≠ p) : T.input d a p = T.input e a p :=
      T.data d e a p (fun i => h i.val i.property)
    have hne : C.eval interpretation (T.input d a) 0 ≠ C.eval interpretation (T.input e a) 0 :=
      by rw [hc,hc,single_apply,single_apply]; exact h
    obtain ⟨r,hr,_,hr'⟩ := R.changed hxy (R.output_outside hn P) hne
    exact hr' ((before d a ⟨r,hr⟩).trans
      ((congrFun he ⟨r,hr⟩).trans (before e a ⟨r,hr⟩).symm))
  have hs' := Finite.surjective_of_injective inj
  obtain ⟨d,rfl⟩ := hs' v
  obtain ⟨e,rfl⟩ := hs' v'
  obtain ⟨a,ha⟩ := Function.ne_iff.mp (show d ≠ e from fun h => hv (congrArg word h))
  exact ⟨T.input d a,T.input e a,by rw [T.reads,T.reads];exact ha,
    fun p h => T.data _ _ _ _ (fun i => h _ i.property),T.fixed _ _,T.fixed _ _,
    before _ _,before _ _⟩

lemma independent_injective (hn : C.NoDeadGates) (hc : C.Computes interpretation (single f))
    (hf : Resilient f E 1) (ht : Access.Testable f E k t) (hk : 2 ≤ k) :
    Set.InjOn R.second ↑(R.early t) := by
  intro i hi j hj heq
  by_contra hne
  let P : Finset ↥E := {i,j}
  have hp : P ⊆ R.early t := insert_subset hi (singleton_subset_iff.mpr hj)
  let a : ↥P := ⟨i,mem_insert_self _ _⟩
  let b : ↥P := ⟨j,mem_insert_of_mem (mem_singleton_self _)⟩
  let v (p : ↥P) := decide (p.val = i)
  have hv : v ≠ fun _ => false := fun h => by simpa [v,a] using congrFun h a
  obtain ⟨x,_,_,_,_,_,hx,_⟩ := R.independent hn hc hf ht hp
    (by rw [show P.card = 2 from card_pair hne];exact hk)
    (S := ∅) (fun _ _ => notMem_empty _) (by simp) (fun _ => false) v _ hv
  have he : v a = v b := (hx a).symm.trans (by
    change traceAt C x (.gate (R.second i)) = v b
    rw [heq]
    exact hx b)
  simp [v,a,b,Ne.symm hne] at he

/-- After the other signals in P have all been set to the chosen value,
the distinguished second wire must still have a changing consumer. -/
theorem expose (hn : C.NoDeadGates) (hc : C.Computes interpretation (single f))
    (hf : Resilient f E 1) (ht : Access.Testable f E k t)
    {P : Finset ↥E} (hP : P ⊆ R.early t) (hp : P.card ≤ k)
    {S : Finset (Fin n)} (hs : ∀ i ∈ P, i.val ∉ S) (hS : S.card ≤ k)
    {i : ↥E} (hi : i ∈ P) (z : BitString n) (b : Bool) :
    ∃ (x y : BitString n) (p : C.Slot),
      C.slotWire p = .gate (R.second i) ∧
      traceAt C x (.gate p.1) ≠ traceAt C y (.gate p.1) ∧
      (∀ j ∈ P, p.1 ≠ R.first j ∧ p.1 ≠ R.second j) ∧
      (∀ e ∈ S, x e = z e ∧ y e = z e) ∧
      ∀ j ∈ P, j ≠ i → traceAt C x (.gate (R.second j)) = b ∧
        traceAt C y (.gate (R.second j)) = b := by
  let v (j : ↥P) := if j.val = i then !b else b
  have hv : (fun _ : ↥P => b) ≠ v := fun h => by
    have hh := congrFun h ⟨i,hi⟩
    cases b <;> simp [v] at hh
  obtain ⟨x,y,hne,hxy,hx,hy,h₁,h₂⟩ := R.independent hn hc hf ht hP hp hs hS z _ _ hv
  have hb (j) (hj : j ∈ P) (h : j ≠ i) :
      traceAt C x (.gate (R.second j)) = b ∧ traceAt C y (.gate (R.second j)) = b :=
    ⟨h₁ ⟨j,hj⟩,(h₂ ⟨j,hj⟩).trans (ite_eq_right h)⟩
  let U := R.starts P ∪ {Wire.gate (R.second i)}
  have hu (e) (he : x e ≠ y e) : Wire.input e ∈ U := by
    by_contra ho
    exact he (hxy e (fun j hj h => ho (Or.inl ⟨j,hj,Or.inl (congrArg Wire.input h.symm)⟩)))
  have hout : C.outputs 0 ∉ U := by
    rintro (h | h)
    · exact R.output_outside hn P h
    obtain ⟨j,hj⟩ := card_pos.mp (Nat.zero_lt_of_lt (mem_filter.mp (hP hi)).2)
    have hl := (mem_filter.mp hj).2
    have hr := output_rank hn (R.second j)
    change C.outputs 0 = .gate (R.second i) at h
    rw [h] at hr
    simp only [Wire.rank] at hr
    omega
  have he : C.eval interpretation x 0 ≠ C.eval interpretation y 0 := by
    rw [hc,hc,single_apply,single_apply]; exact hne
  obtain ⟨p,hp,ho,_,hc'⟩ := escape C _ hu _ hout he
  have hf' (j) (hj : j ∈ P) : p.1 ≠ R.first j :=
    fun h => ho (Or.inl ⟨j,hj,Or.inr (congrArg Wire.gate h)⟩)
  have hs' (j) (hj : j ∈ P) : p.1 ≠ R.second j := by
    intro h
    by_cases hji : j = i
    · subst j
      exact ho (Or.inr (congrArg Wire.gate h))
    rw [h] at hc'
    exact hc' ((hb j hj hji).1.trans (hb j hj hji).2.symm)
  refine ⟨x,y,p,?_,hc',fun j hj => ⟨hf' j hj,hs' j hj⟩,fun e h => ⟨hx e h,hy e h⟩,hb⟩
  rcases hp with hp | hp
  · obtain ⟨j,hj,hp⟩ := R.starts_exit hp (fun h => ho (Or.inl h))
    exact (hs' j hj hp).elim
  · exact hp

end QGCT.Quantum.Components.Chains
