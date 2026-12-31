module

public import QGCT.Consistency.LastKey

/-!
# One local cyclic-invariance test on aligned ternary inputs

Rotating just one triple does not change any assignment's value.
If all such tests pass, any rejected satisfiable exact ternary
input has a rejected reordering with a common key. No assumption
on how the language treats malformed inputs is needed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Faces

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix QGCT.Deletion

variable {d p q m n b k j : ℕ} {F G : Set Word} {x y z : Word}

open Cslib.Complexity.UniformDiagonalization QGCT.Consistency.Benchmark

variable {A B C : Clause ℕ} {φ ψ ρ s t : Formula} {u v w : Term} {τ : ℕ → Bool}


def Stable (F : Set Word) (n : ℕ) :=
  ∀ (s t : Formula) (u v w : Term), Width.Regular n 3 (s ++ [u,v,w]::t) →
    (encCNF (s ++ [u,v,w]::t) ∈ F ↔ encCNF (s ++ [v,w,u]::t) ∈ F)

theorem perm (u v w : Term) : List.Perm [u,v,w] [v,w,u] :=
  List.perm_cons_append_cons (l₁ := [v,w]) (l₂ := []) u (List.Perm.refl _)

theorem rotate_eval (τ : ℕ → Bool) (s t : Formula) (u v w : Term) :
    CNF.eval τ (s ++ [u,v,w]::t) = CNF.eval τ (s ++ [v,w,u]::t) := by
  have h : Clause.eval τ [u,v,w] = Clause.eval τ [v,w,u] := by
    apply Bool.eq_iff_iff.mpr
    simp only [Clause.eval,List.any_eq_true,(perm u v w).mem_iff]
  rw [CNF.eval_append,CNF.eval_append,CNF.eval_cons,CNF.eval_cons,h]

theorem rotate (h : Width.Regular n 3 (s ++ [u,v,w]::t)) :
    Width.Regular n 3 (s ++ [v,w,u]::t) := by
  intro C hc
  rcases List.mem_append.mp hc with hp|hc
  · exact h _ (List.mem_append_left _ hp)
  rcases List.mem_cons.mp hc with rfl|ht
  · obtain ⟨_,hn,ha⟩ := h [u,v,w] (by simp)
    exact ⟨rfl,((perm _ _ _).map _).nodup_iff.mp hn,fun _ hx => ha _ ((perm _ _ _).mem_iff.mpr hx)⟩
  exact h _ (by simp [ht])

theorem sat_stable (n : ℕ) : Stable Prefix.sat.language n := by
  intro s t u v w _
  change (encCNF (s ++ [u,v,w]::t) ∈ Prefix.sat.language ↔
    encCNF (s ++ [v,w,u]::t) ∈ Prefix.sat.language)
  rw [semantics,semantics,decode,decode]
  exact exists_congr fun τ => by rw [rotate_eval]

theorem regular_baseline (h : Width.Regular n 3 (s ++ [u,v,w]::t)) :
    encCNF (s ++ [u,v,w]::t) ∈ baseline ↔ CNF.eval Fragment.dark (s ++ [u,v,w]::t) = true := by
  have he : pinnedValue (s ++ [u,v,w]::t) = Fragment.dark := by
    funext a
    apply Bool.eq_false_iff.mpr
    intro hh
    have := (h _ ((pinnedValue_iff _ _).mp hh).2).1
    simp at this
  constructor
  · rintro (hr|ht)
    · have hh := ((Width.reference_eq _).mp hr).1
      have := hh [u,v,w] (by rw [decode]; simp)
      simp at this
    change test (formula _) = true at ht
    rw [decode] at ht
    rw [← he]
    exact ht
  intro hh
  right
  change test (formula _) = true
  rw [decode]
  rw [← he] at hh
  exact hh

theorem baseline_stable (n : ℕ) : Stable baseline n := by
  intro s t u v w h
  rw [regular_baseline h,regular_baseline (rotate h),rotate_eval]

theorem Stable.first (H : Stable F n) (hr : Width.Regular n 3 (s ++ [u,v,w]::t))
    (he : encCNF (s ++ [u,v,w]::t) ∉ F) (hc : Clause.eval τ [u,v,w] = true) :
    ∃ C, Width.Regular n 3 (s ++ C::t) ∧ encCNF (s ++ C::t) ∉ F ∧
      Clause.eval τ (tip C) = true := by
  have h₁ := rotate hr
  have h₂ := rotate h₁
  have hn₁ := mt (H _ _ _ _ _ hr).mpr he
  have hn₂ := mt (H _ _ _ _ _ h₁).mpr hn₁
  simp [Clause.eval] at hc
  rcases hc with hu|hv|hw
  · exact ⟨_,h₁,hn₁,by simp [tip,Clause.eval,hu]⟩
  · exact ⟨_,h₂,hn₂,by simp [tip,Clause.eval,hv]⟩
  exact ⟨_,hr,he,by simp [tip,Clause.eval,hw]⟩

theorem Stable.arrange (H : Stable F n) (hr : Width.Regular n 3 (s ++ t))
    (he : encCNF (s ++ t) ∉ F) (hs : Key τ s) (ht : CNF.eval τ t = true) :
    ∃ φ, Width.Regular n 3 φ ∧ encCNF φ ∉ F ∧ Key τ φ := by
  induction t generalizing s with
  | nil => exact ⟨_,hr,he,by simpa⟩
  | cons A t ih =>
    obtain ⟨u,v,w,rfl⟩ := Width.three (hr A (by simp)).1
    obtain ⟨hc,ht⟩ := Bool.and_eq_true_iff.mp ht
    obtain ⟨C,hC,hf,hk⟩ := H.first hr he hc
    apply ih (s := s ++ [C]) (by simpa using hC) (by simpa using hf) _ ht
    intro B hb
    rcases List.mem_append.mp hb with h|h
    · exact hs _ h
    rwa [List.mem_singleton.mp h]

theorem Stable.miss (H : Stable F n) (hr : Width.Regular n 3 φ)
    (hb : Bracket F) (he : ¬Right F (encCNF φ)) :
    ∃ ψ τ, Width.Regular n 3 ψ ∧ encCNF ψ ∉ F ∧ Key τ ψ := by
  have hx : encCNF φ ∉ F := fun h => he ⟨hb.2 _,fun _ => h⟩
  have hs : encCNF φ ∈ Prefix.sat.language := by
    by_contra hn
    exact he ⟨hb.2 _,fun h => False.elim (hn h)⟩
  rw [semantics,decode] at hs
  obtain ⟨τ,hτ⟩ := hs
  obtain ⟨ψ,hψ,hn,hk⟩ := H.arrange (s := []) (t := φ) hr hx (by simp [Key]) hτ
  exact ⟨ψ,τ,hψ,hn,hk⟩

end QGCT.Consistency.Faces
