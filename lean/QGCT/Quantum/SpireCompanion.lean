module

public import QGCT.Quantum.SpireInstall

/-!
# The companion reader is either untouched or a copied input
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i j : Fin n} {x z : BitString n} {g h q u v : Fin C.size}
    {p w : Wire n C.size} {b : Bool} {Y Z : Finset (Fin C.size)} {T : Finset (Fin n)} {e : ℕ}
    {r s t l : Fin C.size} {α β : Fin n} {a₁ a₂ a₃ : Fin C.size}

open scoped Classical

variable {f f' : Fin C.size → Form (Wire n C.size)} {μ μ' : Fin n → Fin C.size}
    {T' : Finset (Fin n)} {V' : Finset (Fin C.size)}

namespace Opportunity

variable (a : D.Opportunity k P X Y i j α β g r h s t l q u v a₁ a₂ b)

include a

lemma member : v ∈ D.eleven i j α q u a₂ :=
  mem_insert_of_mem (mem_union_right _ (mem_insert_of_mem (mem_union_right _ a.first)))

lemma companion : a₁ ∈ D.eleven i j α q u a₂ → a₁ ∈ D.exits u := by
  have hf := front_of_twins a.label a.twins.swap
  have hn := independent.absent a.toRegular.independent a.targets a.label a.twins.swap a.away
  intro h
  rcases mem_insert.mp h with e|h
  · exact ((mem_sdiff.mp a.beyond).2 (e ▸ hf)).elim
  rcases (mem_union.mp h).resolve_left hn |> mem_insert.mp with e|h
  · exact ((mem_sdiff.mp a.bottom.remaining).2 (e ▸ hf)).elim
  rcases mem_union.mp h with h|h
  · rw [a.size.2,mem_singleton] at h
    exact ((mem_sdiff.mp a.top_rest).2 (h ▸ hf)).elim
  exact h

lemma companion_pair (h : a₁ ∈ D.eleven i j α q u a₂) :
    D.Pair a₁ (!b) (.input β) (.gate u) := by
  obtain ⟨_,ht⟩ := a.other a.label a.twins a.user
  obtain ⟨_,hp⟩ := a.two (safe_reader a.label a.twins.second).clear.mass
    a.twins.second (a.companion h) (by simp)
  rw [hp.bit ht] at hp
  exact hp

lemma future (h : a₁ ∈ D.eleven i j α q u a₂) (he : a₃ ∈ D.exits a₁) :
    a₃ ∉ D.eleven i j α q u a₂ := by
  have hm := a.external (front_of_twins a.label a.twins.swap) he
  have hu := (exit_lt (a.companion h)).trans (exit_lt he)
  intro e
  rcases mem_insert.mp e with eq|e
  · exact a.different a.label a.twins a.endgate he eq.symm
  rcases mem_union.mp e with z|z
  · exact (mem_sdiff.mp hm).2 (marked_front a.targets z)
  rcases mem_insert.mp z with z|z
  · exact ((exit_lt a.apex.right).trans hu).ne' z
  rcases mem_union.mp z with z|z
  · exact hu.not_ge (a.private_rest _ z hm)
  exact (mem_sdiff.mp hm).2 (a.last z)

lemma edits :
    ∃ F : Fin C.size → Form (Wire n C.size),
      F v = .pass (.fixed b) ∧
      (a₁ ∈ D.eleven i j α q u a₂ → F a₁ = .pass (.lit (.input β) true)) ∧
      ∀ w ∈ D.eleven i j α q u a₂, (F w).deps ⊆ (D.form w).deps ∧
        ∃ R Q, D.EditAt 3 P (triad i j α) (D.eleven i j α q u a₂) ∅
          (D.eleven i j α q u a₂) (fun _ => b) w R Q (F w) := by
  let Z := D.eleven i j α q u a₂
  let T := triad i j α
  have build (p) (hp : p ∈ Z) :
      ∃ f : Form (Wire n C.size), Light f ∧ f.deps ⊆ (D.form p).deps ∧
        D.Holds P T b 12 (fun x => f.eval (traceAt C x) = sig C p x) ∧
        (p = v → f = .pass (.fixed b)) ∧
        (p = a₁ → f = .pass (.lit (.input β) true)) := by
    by_cases h : p = v
    · subst p
      exact ⟨_,Light.fixed b,empty_subset _,(Holds.weaken a.fixed_user (by decide)).map
        (fun _ e => e.symm),fun _ => rfl,fun e => (a.twins.ne e).elim⟩
    by_cases he : p = a₁
    · subst p
      have hs := a.companion_pair hp
      refine ⟨_,Light.relay (.input β),singleton_subset_iff.mpr (mem_filter.mp hs.left).2,
        ?_,fun e => (h e).elim,fun _ => rfl⟩
      have hu := (hs.swap.value a.toRules T b).join a.fixed
      apply (hu.weaken (by decide)).map
      intro x hx
      obtain ⟨he,hx⟩ := hx
      change traceAt C x (.input β) = sig C a₁ x
      rw [he,hx]
      cases b <;> simp [operation]
    obtain ⟨f,hf,hd,hv⟩ := (mem_filter.mp (a.paid hp)).2.2
    exact ⟨_,hf,hd,hv,fun e => (h e).elim,fun e => (he e).elim⟩
  let _ : Nonempty (Form (Wire n C.size)) := ⟨.pass (.fixed b)⟩
  choose! F hl hd hv hf hg using build
  refine ⟨F,hf v a.member rfl,fun h => hg _ h rfl,?_⟩
  intro p hp
  obtain ⟨R,hR,hr,he⟩ := hv p hp
  exact ⟨hd _ hp,R,T,hR,hr,le_rfl,a.toFork.size.le,(hl _ hp).ordinary,fun _ => hl _ hp,
    fun q h => ⟨(D.prior _ _ (hd _ hp h)).1,(D.prior _ _ (hd _ hp h)).2,
      notMem_empty _,p,hp,hd _ hp h⟩,he⟩

end Opportunity

end QGCT.Quantum.Residual.Frame
