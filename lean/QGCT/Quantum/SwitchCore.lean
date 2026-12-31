module

public import QGCT.Quantum.ArcResilience

/-!
# A five-position change of successors on a cycle

Two cyclic orders on five cutting points agree on the intervening
paths. Subdividing any path keeps both orders cyclic. The cutting
points will represent the two alternative Hamiltonian witnesses.
-/

@[expose] public section

noncomputable section

open Finset Equiv Equiv.Perm
open QGCT.BooleanSemantics

namespace QGCT.Quantum.Switch

variable {m : ℕ}

structure Frame (m : ℕ) where
  g : Fin m
  r : Fin m
  a : Fin m
  b : Fin m
  c : Fin m
  gr : g ≠ r
  ga : g ≠ a
  gb : g ≠ b
  gc : g ≠ c
  ra : r ≠ a
  rb : r ≠ b
  rc : r ≠ c
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c

namespace Frame

variable (F : Frame m)

def cuts : Finset (Fin m) := {F.g, F.r, F.a, F.b, F.c}

@[simp] lemma mem_cuts {p : Fin m} : p ∈ F.cuts ↔
    p = F.g ∨ p = F.r ∨ p = F.a ∨ p = F.b ∨ p = F.c := by simp [cuts]

def turn : Perm (Fin m) :=
  swap F.g F.c * swap F.g F.b * swap F.g F.a * swap F.g F.r

def start : Perm (Fin m) :=
  swap F.g F.a * swap F.g F.r * swap F.g F.c * swap F.g F.b

@[simp] lemma turn_g : F.turn F.g = F.r := by
  rw [turn, Perm.mul_apply, Perm.mul_apply, Perm.mul_apply,
    swap_apply_left,
    swap_apply_of_ne_of_ne F.gr.symm F.ra,
    swap_apply_of_ne_of_ne F.gr.symm F.rb,
    swap_apply_of_ne_of_ne F.gr.symm F.rc]

@[simp] lemma turn_r : F.turn F.r = F.a := by
  rw [turn, Perm.mul_apply, Perm.mul_apply, Perm.mul_apply,
    swap_apply_right,
    swap_apply_left,
    swap_apply_of_ne_of_ne F.ga.symm F.ab,
    swap_apply_of_ne_of_ne F.ga.symm F.ac]

@[simp] lemma turn_a : F.turn F.a = F.b := by
  rw [turn, Perm.mul_apply, Perm.mul_apply, Perm.mul_apply,
    swap_apply_of_ne_of_ne F.ga.symm F.ra.symm,
    swap_apply_right,
    swap_apply_left,
    swap_apply_of_ne_of_ne F.gb.symm F.bc]

@[simp] lemma turn_b : F.turn F.b = F.c := by
  rw [turn, Perm.mul_apply, Perm.mul_apply, Perm.mul_apply,
    swap_apply_of_ne_of_ne F.gb.symm F.rb.symm,
    swap_apply_of_ne_of_ne F.gb.symm F.ab.symm,
    swap_apply_right,
    swap_apply_left]

@[simp] lemma turn_c : F.turn F.c = F.g := by
  rw [turn, Perm.mul_apply, Perm.mul_apply, Perm.mul_apply,
    swap_apply_of_ne_of_ne F.gc.symm F.rc.symm,
    swap_apply_of_ne_of_ne F.gc.symm F.ac.symm,
    swap_apply_of_ne_of_ne F.gc.symm F.bc.symm,
    swap_apply_right]

@[simp] lemma start_g : F.start F.g = F.b := by
  rw [start, Perm.mul_apply, Perm.mul_apply, Perm.mul_apply,
    swap_apply_left,
    swap_apply_of_ne_of_ne F.gb.symm F.bc,
    swap_apply_of_ne_of_ne F.gb.symm F.rb.symm,
    swap_apply_of_ne_of_ne F.gb.symm F.ab.symm]

@[simp] lemma start_b : F.start F.b = F.c := by
  rw [start, Perm.mul_apply, Perm.mul_apply, Perm.mul_apply,
    swap_apply_right,
    swap_apply_left,
    swap_apply_of_ne_of_ne F.gc.symm F.rc.symm,
    swap_apply_of_ne_of_ne F.gc.symm F.ac.symm]

@[simp] lemma start_c : F.start F.c = F.r := by
  rw [start, Perm.mul_apply, Perm.mul_apply, Perm.mul_apply,
    swap_apply_of_ne_of_ne F.gc.symm F.bc.symm,
    swap_apply_right,
    swap_apply_left,
    swap_apply_of_ne_of_ne F.gr.symm F.ra]

@[simp] lemma start_r : F.start F.r = F.a := by
  rw [start, Perm.mul_apply, Perm.mul_apply, Perm.mul_apply,
    swap_apply_of_ne_of_ne F.gr.symm F.rb,
    swap_apply_of_ne_of_ne F.gr.symm F.rc,
    swap_apply_right,
    swap_apply_left]

@[simp] lemma start_a : F.start F.a = F.g := by
  rw [start, Perm.mul_apply, Perm.mul_apply, Perm.mul_apply,
    swap_apply_of_ne_of_ne F.ga.symm F.ab,
    swap_apply_of_ne_of_ne F.ga.symm F.ac,
    swap_apply_of_ne_of_ne F.ga.symm F.ra.symm,
    swap_apply_right]

lemma turn_fixed {p : Fin m} (h : p ∉ F.cuts) : F.turn p = p := by
  simp only [mem_cuts, not_or] at h
  simp [turn, swap_apply_def, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]

lemma start_fixed {p : Fin m} (h : p ∉ F.cuts) : F.start p = p := by
  simp only [mem_cuts, not_or] at h
  simp [start, swap_apply_def, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]

private lemma cycle_of_order {Q : Perm (Fin m)} (h : ∀ z ∉ F.cuts, Q z = z)
    (hs : ∀ x ∈ F.cuts, Q.SameCycle F.g x) : Q ∈ cyclesOn F.cuts := by
  have hin (x : Fin m) (hx : x ∈ F.cuts) : Q x ∈ F.cuts := by
    by_contra he
    exact he ((Q.injective (h _ he)).symm ▸ hx)
  refine mem_cyclesOn.mpr ⟨⟨⟨fun _ hx => hin _ hx, Q.injective.injOn, ?_⟩,
    fun _ hx _ hy => (hs _ hx).symm.trans (hs _ hy)⟩, h⟩
  intro z hz
  refine ⟨Q.symm z, ?_, Q.apply_symm_apply z⟩
  by_contra he
  exact he (((h _ he).symm.trans (Q.apply_symm_apply z)).symm ▸ (show z ∈ F.cuts from hz))

lemma cyclic_start : F.start ∈ cyclesOn F.cuts := by
  apply F.cycle_of_order (fun _ h => F.start_fixed h)
  have h₀ : F.start.SameCycle F.g F.g := SameCycle.rfl
  have h₁ := h₀.apply_right
  rw [start_g] at h₁
  have h₂ := h₁.apply_right
  rw [start_b] at h₂
  have h₃ := h₂.apply_right
  rw [start_c] at h₃
  have h₄ := h₃.apply_right
  rw [start_r] at h₄
  intro x hx
  rcases F.mem_cuts.mp hx with rfl | rfl | rfl | rfl | rfl <;> assumption

lemma cyclic_alternate : F.start * F.turn ∈ cyclesOn F.cuts := by
  apply F.cycle_of_order (fun p h => by rw [Perm.mul_apply, F.turn_fixed h, F.start_fixed h])
  have h₀ : (F.start * F.turn).SameCycle F.g F.g := SameCycle.rfl
  have h₁ := h₀.apply_right
  rw [Perm.mul_apply, turn_g, start_r] at h₁
  have h₂ := h₁.apply_right
  rw [Perm.mul_apply, turn_a, start_b] at h₂
  have h₃ := h₂.apply_right
  rw [Perm.mul_apply, turn_c, start_g] at h₃
  have h₄ := h₃.apply_right
  rw [Perm.mul_apply, turn_b, start_c] at h₄
  intro x hx
  rcases F.mem_cuts.mp hx with rfl | rfl | rfl | rfl | rfl <;> assumption

structure Aligned (H : Frame m) (S : Finset (Fin m)) (Q : Perm (Fin m)) : Prop where
  first : Q ∈ cyclesOn S
  second : Q * H.turn ∈ cyclesOn S
  inside : H.cuts ⊆ S

lemma aligned_start : F.Aligned F.cuts F.start :=
  ⟨F.cyclic_start, F.cyclic_alternate, Subset.rfl⟩

variable {F} {Q : Perm (Fin m)} {S : Finset (Fin m)}

lemma Aligned.insert_vertex (h : F.Aligned S Q) {p x : Fin m} (hp : p ∈ S) (hx : x ∉ S) :
    F.Aligned (insert x S) (Q * swap p x) := by
  have hie : (insert x S).erase x = S := erase_insert hx
  constructor
  · apply extend_mem_cyclesOn _ _ (mem_insert_self _ _)
    · rw [hie]; exact h.first
    · rw [hie]; exact hp
  · have hx' : F.turn⁻¹ x = x := F.turn.symm_apply_eq.mpr (F.turn_fixed (fun hc => hx (h.inside hc))).symm
    have hp' : F.turn⁻¹ p ∈ S := by
      by_contra hn
      have he := F.turn_fixed (fun hc => hn (h.inside hc))
      exact hn (he ▸ (show F.turn (F.turn⁻¹ p) ∈ S from by simpa using hp))
    rw [mul_assoc, swap_mul_eq_mul_swap, ← mul_assoc, hx']
    apply extend_mem_cyclesOn _ _ (mem_insert_self _ _)
    · rw [hie]; exact h.second
    · rw [hie]; exact hp'
  · exact h.inside.trans (subset_insert _ _)

end Frame
end QGCT.Quantum.Switch
