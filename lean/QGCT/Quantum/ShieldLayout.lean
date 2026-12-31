module

public import QGCT.Quantum.ShieldOrder

/-!
# Embedding both orders in a larger vertex set

A color records the next cutting point along each shared path. Only a
departure from a cutting point can change the color. This invariant
will let us contract a candidate tour back to its nine choices.
-/

@[expose] public section

noncomputable section

open Finset Equiv Equiv.Perm QGCT.BooleanSemantics

namespace QGCT.Quantum.Shield

variable {m : ℕ} (p : Label ↪ Fin m)

def cuts := univ.image p

@[simp] lemma mem_cuts (i) : p i ∈ cuts p := mem_image_of_mem _ (mem_univ _)

@[simp] lemma cuts_card : (cuts p).card = 9 := by
  rw [cuts,card_image_of_injective _ p.injective]
  simp

structure Layout (X : Finset (Fin m)) (Q : Perm (Fin m)) : Prop where
  inside : cuts p ⊆ X
  first : Q ∈ cyclesOn X
  second : ∃ P ∈ cyclesOn X, (∀ i, P (p i) = Q (p (turn i))) ∧ ∀ z ∉ cuts p, P z = Q z
  colors : ∃ c : Fin m → Label, (∀ i, c (p i) = i) ∧ (∀ i, c (Q (p i)) = route i) ∧
    ∀ z ∉ cuts p, c (Q z) = c z

open Classical in
private def liftPerm (s : Perm Label) : Perm (Fin m) :=
  ofSubtype ((Equiv.ofInjective p p.injective).permCongr s)

private lemma lift_apply (s : Perm Label) (i : Label) : liftPerm p s (p i) = p (s i) := by
  let e := Equiv.ofInjective p p.injective
  change (ofSubtype (e.permCongr s)) (e i) = _
  rw [ofSubtype_apply_coe,permCongr_apply,Equiv.symm_apply_apply]
  rfl

private lemma lift_outside (s : Perm Label) (z : Fin m) (hz : z ∉ cuts p) :
    liftPerm p s z = z := by
  apply ofSubtype_apply_of_not_mem
  rintro ⟨i,rfl⟩
  exact hz (mem_cuts _ _)

private lemma lift_cycle (s : Perm Label) (hs : ∀ i, ∃ t : Label, (s^[t.val]) 0 = i) :
    liftPerm p s ∈ cyclesOn (cuts p) := by
  let Q := liftPerm p s
  have hn (t : ℕ) : Q.SameCycle (p 0) (p ((s^[t]) 0)) := by
    induction t with
    | zero => exact SameCycle.rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply',← lift_apply]
      exact ih.apply_right
  have hh (x : Fin m) (hx : x ∈ cuts p) : Q.SameCycle (p 0) x := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨t,ht⟩ := hs i
    rw [← ht]
    exact hn _
  refine mem_cyclesOn.mpr ⟨⟨⟨?_,Q.injective.injOn,?_⟩,fun _ hx _ hy =>
    (hh _ hx).symm.trans (hh _ hy)⟩,lift_outside p s⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    rw [lift_apply]
    exact mem_cuts _ _
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact ⟨p (s.symm i),mem_cuts _ _,by rw [lift_apply,Equiv.apply_symm_apply]⟩

private lemma base_order (s : Label → Label)
    (hs : ∀ i j, s i = s j → i = j) (hc : ∀ i, ∃ t : Label, (s^[t.val]) 0 = i) :
    ∃ Q ∈ cyclesOn (cuts p), (∀ i, Q (p i) = p (s i)) ∧ ∀ z ∉ cuts p, Q z = z := by
  let S := Equiv.ofBijective s (Finite.injective_iff_bijective.mp fun i j => hs i j)
  exact ⟨_,lift_cycle p S hc,lift_apply p S,lift_outside p S⟩

theorem base : ∃ Q, Layout p (cuts p) Q ∧ ∀ i, Q (p i) = p (route i) := by
  obtain ⟨Q,hQ,hq,hq'⟩ := base_order p route (by decide) (by decide)
  obtain ⟨P,hP,hp,hp'⟩ := base_order p (fun i => route (turn i)) (by decide) (by decide)
  let c := Function.invFun p
  have he : ∀ i, c (p i) = i := Function.leftInverse_invFun p.injective
  refine ⟨Q,⟨le_rfl,hQ,⟨P,hP,fun i => (hp i).trans (hq _).symm,
      fun z hz => (hp' _ hz).trans (hq' _ hz).symm⟩,
      ⟨c,he,fun i => by rw [hq,he],fun z hz => by rw [hq' _ hz]⟩⟩,hq⟩

namespace Layout

variable {p : Label ↪ Fin m} {X : Finset (Fin m)} {Q : Perm (Fin m)}

private lemma rewrite_swap {x y : Fin m} (hy : Q y = y) (a : Fin m) :
    (Q * swap x y) a = swap (Q x) y (Q a) := by
  rw [Perm.mul_apply]
  by_cases h : a = x
  · rw [h,swap_apply_left,swap_apply_left,hy]
  by_cases h' : a = y
  · rw [h',swap_apply_right,hy,swap_apply_right]
  rw [swap_apply_of_ne_of_ne h h',swap_apply_of_ne_of_ne (Q.injective.ne h)
    (fun e => h' (Q.injective (e.trans hy.symm)))]

theorem insert_vertex (h : Layout p X Q) {x y : Fin m} (hx : x ∈ X) (hy : y ∉ X) :
    Layout p (insert y X) (Q * swap x y) := by
  have ins {P : Perm (Fin m)} {u : Fin m} (hp : P ∈ cyclesOn X) (hu : u ∈ X) :
      P * swap u y ∈ cyclesOn (insert y X) :=
    extend_mem_cyclesOn (by simpa [hy] using hp) (by simpa [hy] using hu) (mem_insert_self _ _)
  have hqy := (mem_cyclesOn.mp h.first).2 y hy
  refine ⟨h.inside.trans (subset_insert _ _),ins h.first hx,?_,?_⟩
  · obtain ⟨P,hP,ht,ho⟩ := h.second
    let u := P.symm (Q x)
    have hu : u ∈ X := (mem_cyclesOn.mp hP).1.inv.1.mapsTo ((mem_cyclesOn.mp h.first).1.1.mapsTo hx)
    have he : P u = Q x := P.apply_symm_apply _
    have hpy := (mem_cyclesOn.mp hP).2 y hy
    refine ⟨_,ins hP hu,fun i => ?_,fun z hz => ?_⟩
    · rw [rewrite_swap hpy,rewrite_swap hqy,he,ht]
    rw [rewrite_swap hpy,rewrite_swap hqy,he,ho _ hz]
  obtain ⟨c,hc,ht,ho⟩ := h.colors
  let d (z : Fin m) := if z = y then c (Q x) else c z
  have hdy : d y = c (Q x) := by simp [d]
  have hdx (z : Fin m) (hz : z ≠ y) : d z = c z := by simp [d,hz]
  have hd (z : Fin m) (hz : z ≠ y) : d ((Q * swap x y) z) = c (Q z) := by
    by_cases e : z = x
    · rw [e,Perm.mul_apply,swap_apply_left,hqy,hdy]
    rw [Perm.mul_apply,swap_apply_of_ne_of_ne e hz,hdx _ (fun e => hz (Q.injective (e.trans hqy.symm)))]
  have hn (i) : p i ≠ y := ne_of_mem_of_not_mem (h.inside (mem_cuts p i)) hy
  refine ⟨d,fun i => (hdx _ (hn i)).trans (hc _),fun i => (hd _ (hn i)).trans (ht _),?_⟩
  intro z hz
  by_cases e : z = y
  · have hne : Q x ≠ y := ne_of_mem_of_not_mem ((mem_cyclesOn.mp h.first).1.1.mapsTo hx) hy
    rw [e,Perm.mul_apply,swap_apply_right,hdy,hdx _ hne]
  rw [hd _ e,hdx _ e,ho z hz]

end Layout

end QGCT.Quantum.Shield
