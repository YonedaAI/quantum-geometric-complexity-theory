module

public import QGCT.BooleanSemantics.CycleCounts

/-!
# Prescribing disjoint segments of a spanning cycle

Subdivide many edges independently. To request an arc i → j, move the
three consecutive vertices j,s,b from immediately after r to immediately
after i. This changes only three outgoing edges.
-/

@[expose] public section

noncomputable section

open Finset Equiv Equiv.Perm QGCT.BooleanSemantics

namespace QGCT.Quantum.Access

variable {m : ℕ} {S : Finset (Fin m)} {σ : Perm (Fin m)}

theorem subdivide {T : Type} [Fintype T] (a b : T → Fin m)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hi : ∀ j, a j ∈ S) (ho : ∀ j, b j ∉ S) (hσ : σ ∈ cyclesOn S) :
    ∃ τ ∈ cyclesOn (S ∪ univ.image b), (∀ j, τ (a j) = b j) ∧
      ∀ x ∈ S, (∀ j, x ≠ a j) → τ x = σ x := by
  classical
  suffices h : ∀ U : Finset T, ∃ τ ∈ cyclesOn (S ∪ U.image b),
      (∀ j ∈ U, τ (a j) = b j) ∧ ∀ x ∈ S, (∀ j ∈ U, x ≠ a j) → τ x = σ x by
    simpa using h univ
  intro U
  induction U using Finset.induction_on with
  | empty => exact ⟨σ,by simpa,by simp,fun _ _ _ => rfl⟩
  | @insert i U hn ih =>
    obtain ⟨τ,hτ,hx,hy⟩ := ih
    have hnew : b i ∉ S ∪ U.image b := notMem_union.mpr ⟨ho i,fun h => by
      obtain ⟨j,hj,hji⟩ := mem_image.mp h
      exact hn ((hb hji) ▸ hj)⟩
    rw [image_insert,union_insert]
    refine ⟨τ * swap (a i) (b i),extend_mem_cyclesOn ?_ ?_ (mem_insert_self _ _),?_,?_⟩
    · simpa only [erase_insert hnew] using hτ
    · simpa only [erase_insert hnew] using
        (show a i ∈ S ∪ U.image b from mem_union_left _ (hi i))
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · rw [Perm.mul_apply,swap_apply_left,(mem_cyclesOn.mp hτ).2 _ hnew]
      · rw [Perm.mul_apply,swap_apply_of_ne_of_ne (fun h : a j = a i => hn ((ha h) ▸ hj))
          (fun h : a j = b i => ho i (h ▸ hi j)),hx j hj]
    · intro x hx hz
      rw [Perm.mul_apply,swap_apply_of_ne_of_ne (hz i (mem_insert_self _ _))
        (fun h : x = b i => ho i (h ▸ hx))]
      exact hy x hx (fun j hj => hz _ (mem_insert_of_mem hj))

theorem move_segment {i j r s b : Fin m} (hc : σ.IsCycleOn Set.univ)
    (hr : σ r = j) (hj : σ j = s) (hs : σ s = b)
    (hir : i ≠ r) (hij : i ≠ j) (his : i ≠ s) (hib : i ≠ b)
    (hrj : r ≠ j) (hrs : r ≠ s) (hrb : r ≠ b)
    (hjs : j ≠ s) (hjb : j ≠ b) (hsb : s ≠ b) :
    ∃ τ : Perm (Fin m), τ.IsCycleOn Set.univ ∧ τ i = j ∧ τ r = σ b ∧ τ b = σ i ∧
      ∀ x, x ≠ i → x ≠ r → x ≠ b → τ x = σ x := by
  have h₁ := contract_mem_cyclesOn (mem_cyclesOn_univ.mpr hc) (mem_univ r) hr
  have h₂ := contract_mem_cyclesOn h₁ (mem_erase.mpr ⟨hrj,mem_univ _⟩)
    (show (σ * swap r j) r = s by rw [Perm.mul_apply,swap_apply_left,hj])
  have h₃ := contract_mem_cyclesOn h₂ (mem_erase.mpr ⟨hrs,mem_erase.mpr ⟨hrj,mem_univ _⟩⟩)
    (show (σ * swap r j * swap r s) r = b by
      rw [Perm.mul_apply,swap_apply_left,Perm.mul_apply,swap_apply_of_ne_of_ne hrs.symm hjs.symm,hs])
  have h₄ := extend_mem_cyclesOn h₃
    (mem_erase.mpr ⟨hib,mem_erase.mpr ⟨his,mem_erase.mpr ⟨hij,mem_univ _⟩⟩⟩)
    (mem_erase.mpr ⟨hsb.symm,mem_erase.mpr ⟨hjb.symm,mem_univ _⟩⟩)
  have h₅ := extend_mem_cyclesOn h₄
    (mem_erase.mpr ⟨his,mem_erase.mpr ⟨hij,mem_univ _⟩⟩)
    (mem_erase.mpr ⟨hjs.symm,mem_univ _⟩)
  have h₆ := extend_mem_cyclesOn h₅ (mem_erase.mpr ⟨hij,mem_univ _⟩) (mem_univ _)
  refine ⟨_,mem_cyclesOn_univ.mp h₆,?_,?_,?_,?_⟩
  · simp [Perm.mul_apply,swap_apply_of_ne_of_ne,hrj.symm,hij.symm,hjs,hjb,hr]
  · simp [Perm.mul_apply,swap_apply_of_ne_of_ne,hir.symm,hrj,hrs,hrb,hrb.symm,hsb.symm,hjb.symm]
  · simp [Perm.mul_apply,swap_apply_of_ne_of_ne,hib.symm,hjb.symm,hsb.symm,hir,hij,his,hib]
  intro x hxi hxr hxb
  by_cases hxj : x = j
  · subst x
    simp [Perm.mul_apply,swap_apply_of_ne_of_ne,his.symm,hsb,hrs.symm,hj]
  by_cases hxs : x = s
  · subst x
    simp [Perm.mul_apply,swap_apply_of_ne_of_ne,hxi,hxj,hxr,hs]
  simp only [Perm.mul_apply,swap_apply_of_ne_of_ne hxi hxj,
    swap_apply_of_ne_of_ne hxi hxs,swap_apply_of_ne_of_ne hxi hxb,
    swap_apply_of_ne_of_ne hxr hxb,swap_apply_of_ne_of_ne hxr hxs,
    swap_apply_of_ne_of_ne hxr hxj]

end QGCT.Quantum.Access
