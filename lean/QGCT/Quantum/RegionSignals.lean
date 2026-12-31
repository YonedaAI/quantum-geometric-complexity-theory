module

public import QGCT.Quantum.Regions

/-!
# Simultaneous control of the exits of arbitrary input regions

The data indexed by the test must be recoverable from the selected
exit signals. Late query variables cannot change those signals. Equal
finite cardinalities force the word map to be a bijection, so varying
one exit while fixing the others must change an outside consumer.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean

namespace QGCT.Quantum.Components.Regions

variable {n k t : ℕ} {C : Circuit signature n 1} {E : Finset (Fin n)} {f : BooleanFunction n}
  (R : Regions C E)

/-- Realize any two different words on the selected exit gates
by two inputs with opposite output, while respecting the masks. -/
theorem independent (hn : C.NoDeadGates) (hc : C.Computes interpretation (single f))
    (ht : Access.Testable f E k t)
    {P : Finset ↥E} (hP : P ⊆ R.early t) (hp : P.card ≤ k)
    {S : Finset (Fin n)} (hs : ∀ i ∈ P, i.val ∉ S) (hS : S.card ≤ k)
    (z : BitString n) (v v' : ↥P → Bool) (hv : v ≠ v') :
    ∃ x y : BitString n, f x ≠ f y ∧ (∀ e, (∀ i ∈ P, i.val ≠ e) → x e = y e) ∧
      (∀ e ∈ S, x e = z e) ∧ (∀ e ∈ S, y e = z e) ∧
      (∀ j : ↥P, traceAt C x (.gate (R.tip j.val)) = v j) ∧
      (∀ j : ↥P, traceAt C y (.gate (R.tip j.val)) = v' j) := by
  classical
  obtain ⟨j,_⟩ := Function.ne_iff.mp hv
  obtain ⟨l,hl,hmax⟩ := exists_max_image P R.tip ⟨j.val,j.property⟩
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
  let word (d : ↥P → Bool) (i : ↥P) := traceAt C (T.input d j) (.gate (R.tip i.val))
  have before (d : ↥P → Bool) (a i : ↥P) :
      traceAt C (T.input d a) (.gate (R.tip i.val)) = word d i := by
    have hxy (e) (h : ∀ r ∈ R.after l, r.val ≠ e) : T.input d a e = T.input d j e := by
      apply T.address
      intro he
      obtain ⟨r,hr,he⟩ := mem_image.mp he
      exact h r hr he
    have hout := R.tip_outside (R.after l) i.val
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
    (ht : Access.Testable f E k t) (hk : 2 ≤ k) :
    Set.InjOn R.tip ↑(R.early t) := by
  intro i hi j hj heq
  by_contra hne
  let P : Finset ↥E := {i,j}
  have hp : P ⊆ R.early t := insert_subset hi (singleton_subset_iff.mpr hj)
  let a : ↥P := ⟨i,mem_insert_self _ _⟩
  let b : ↥P := ⟨j,mem_insert_of_mem (mem_singleton_self _)⟩
  let v (p : ↥P) := decide (p.val = i)
  have hv : v ≠ fun _ => false := fun h => by simpa [v,a] using congrFun h a
  obtain ⟨x,_,_,_,_,_,hx,_⟩ := R.independent hn hc ht hp
    (by rw [show P.card = 2 from card_pair hne];exact hk)
    (S := ∅) (fun _ _ => notMem_empty _) (by simp) (fun _ => false) v _ hv
  have he : v a = v b := (hx a).symm.trans (by
    change traceAt C x (.gate (R.tip i)) = v b
    rw [heq]
    exact hx b)
  simp [v,a,b,Ne.symm hne] at he

/-- After the other signals in P have all been set to the chosen value,
the distinguished exit wire must still have a changing consumer. -/
theorem expose (hn : C.NoDeadGates) (hc : C.Computes interpretation (single f))
    (ht : Access.Testable f E k t)
    {P : Finset ↥E} (hP : P ⊆ R.early t) (hp : P.card ≤ k)
    {S : Finset (Fin n)} (hs : ∀ i ∈ P, i.val ∉ S) (hS : S.card ≤ k)
    {i : ↥E} (hi : i ∈ P) (z : BitString n) (b : Bool) :
    ∃ (x y : BitString n) (p : C.Slot),
      C.slotWire p = .gate (R.tip i) ∧
      traceAt C x (.gate p.1) ≠ traceAt C y (.gate p.1) ∧
      (∀ j ∈ P, p.1 ∉ R.cover j) ∧
      (∀ e ∈ S, x e = z e ∧ y e = z e) ∧
      ∀ j ∈ P, j ≠ i → traceAt C x (.gate (R.tip j)) = b ∧
        traceAt C y (.gate (R.tip j)) = b := by
  let v (j : ↥P) := if j.val = i then !b else b
  have hv : (fun _ : ↥P => b) ≠ v := fun h => by
    have hh := congrFun h ⟨i,hi⟩
    cases b <;> simp [v] at hh
  obtain ⟨x,y,hne,hxy,hx,hy,h₁,h₂⟩ := R.independent hn hc ht hP hp hs hS z _ _ hv
  have hb (j) (hj : j ∈ P) (h : j ≠ i) :
      traceAt C x (.gate (R.tip j)) = b ∧ traceAt C y (.gate (R.tip j)) = b :=
    ⟨h₁ ⟨j,hj⟩,(h₂ ⟨j,hj⟩).trans (ite_eq_right h)⟩
  let U := R.starts P ∪ {Wire.gate (R.tip i)}
  have hu (e) (he : x e ≠ y e) : Wire.input e ∈ U := by
    by_contra ho
    exact he (hxy e (fun j hj h => ho (Or.inl ⟨j,hj,Or.inl (congrArg Wire.input h.symm)⟩)))
  have hout : C.outputs 0 ∉ U := by
    rintro (h | h)
    · exact R.output_outside hn P h
    obtain ⟨j,hj⟩ := card_pos.mp (Nat.zero_lt_of_lt (mem_filter.mp (hP hi)).2)
    have hl := (mem_filter.mp hj).2
    have hr := output_rank hn (R.tip j)
    change C.outputs 0 = .gate (R.tip i) at h
    rw [h] at hr
    simp only [Wire.rank] at hr
    omega
  have he : C.eval interpretation x 0 ≠ C.eval interpretation y 0 := by
    rw [hc,hc,single_apply,single_apply]; exact hne
  obtain ⟨p,hp,ho,_,hc'⟩ := escape C _ hu _ hout he
  have hf' (j) (hj : j ∈ P) : p.1 ∉ R.body j :=
    fun h => ho (Or.inl ⟨j,hj,Or.inr ⟨_,h,rfl⟩⟩)
  have hs' (j) (hj : j ∈ P) : p.1 ≠ R.tip j := by
    intro h
    by_cases hji : j = i
    · subst j
      exact ho (Or.inr (congrArg Wire.gate h))
    rw [h] at hc'
    exact hc' ((hb j hj hji).1.trans (hb j hj hji).2.symm)
  refine ⟨x,y,p,?_,hc',fun j hj h => (mem_insert.mp h).elim (hs' j hj) (hf' j hj),fun e h => ⟨hx e h,hy e h⟩,hb⟩
  rcases hp with hp | hp
  · obtain ⟨j,hj,hp⟩ := R.starts_exit hp (fun h => ho (Or.inl h))
    exact (hs' j hj hp).elim
  · exact hp

lemma covers_disjoint (hn : C.NoDeadGates) (hc : C.Computes interpretation (single f))
    (ht : Access.Testable f E k t) (hk : 2 ≤ k) :
    Set.PairwiseDisjoint ↑(R.early t) R.cover := by
  intro i hi j hj hne
  apply disjoint_left.mpr
  intro g hg hg'
  rcases mem_insert.mp hg with h | h <;> rcases mem_insert.mp hg' with h' | h'
  · exact hne (R.independent_injective hn hc ht hk hi hj (h.symm.trans h'))
  · exact R.outside i j (h ▸ h')
  · exact R.outside j i (h' ▸ h)
  · exact disjoint_left.mp (R.separate i j hne) h h'

end QGCT.Quantum.Components.Regions
