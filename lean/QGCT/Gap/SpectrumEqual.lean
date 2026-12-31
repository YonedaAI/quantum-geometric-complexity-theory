module

public import QGCT.Gap.SpectrumLoads

/-!
# Extracting a common integer value at every occurrence

At a vertex with the three different two-color lists,
the three capacity inequalities force equality of the
selected weights. Propagating this identity around the
cycle makes the value independent of the occurrence.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Spectrum

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {V E I : Type} {n m k b N M : ℕ}

open Separate.Lists

namespace Network

variable [Fintype V] [Fintype E] {A : System V E}

variable {u : Edge V E → Color → ℕ}

def red (u : Edge V E → Color → ℕ) (i : Occ V E) := u (near i 3) 0

def value (u : Edge V E → Color → ℕ) (v : V) := red u (origin v)

namespace Decode

variable (h : (graph A).Coloring b u)
include h

theorem row (d : Edge V E) : u d 0 + u d 1 + u d 2 = b := by
  have := h.exact d
  simpa [Separate.Lists.Graph.row,Color,Fin.sum_univ_succ,Nat.add_assoc] using this

theorem spin (p : Point V E) (e f g : Edge V E)
    (hm : ∀ c, (graph A).port u p c = u e c + u f c + u g c)
    (he : ¬ (graph A).allowed e 2) (hf : ¬ (graph A).allowed f 0)
    (hg : ¬ (graph A).allowed g 1) :
    u e 0 = u f 1 ∧ u e 0 = u g 2 := by
  have hl (c : Color) : u e c + u f c + u g c ≤ b :=
    (hm c).symm.le.trans (h.capacity _ _)
  have := hl 0
  have := hl 1
  have := hl 2
  have := h.supported _ _ he
  have := h.supported _ _ hf
  have := h.supported _ _ hg
  have := row h e
  have := row h f
  have := row h g
  omega

theorem point_p (i : Occ V E) : red u i = u (near i 0) 1 ∧
    red u i = u (near ((ring A).next.symm i) 2) 2 := by
  apply spin h (node i 0) (near i 3) (near i 0) (near ((ring A).next.symm i) 2)
  · intro c
    rw [at_p]
    ac_rfl
  all_goals simp [graph,allowed,near]

theorem point_q (i : Occ V E) :
    red u i = u (near i 1) 0 ∧ red u i = u (near i 4) 2 := by
  have hs := spin h (node i 1) (near i 1) (near i 0) (near i 4)
    (by intro c; rw [at_q]; ac_rfl)
    (by simp [graph,allowed,near]) (by simp [graph,allowed,near]) (by simp [graph,allowed,near])
  have he := (point_p h i).1.trans hs.1.symm
  exact ⟨he,he.trans hs.2⟩

theorem point_r (i : Occ V E) :
    red u i = u (near i 2) 2 ∧ red u i = u (near i 5) 1 := by
  have hs := spin h (node i 2) (near i 1) (near i 5) (near i 2)
    (by intro c; rw [at_r]; ac_rfl)
    (by simp [graph,allowed,near]) (by simp [graph,allowed,near]) (by simp [graph,allowed,near])
  have he := (point_q h i).1
  exact ⟨he.trans hs.2,he.trans hs.1⟩

theorem same (i : Occ V E) : red u ((ring A).next i) = red u i := by
  rw [(point_p h _).2,Equiv.symm_apply_apply,← (point_r h i).1]

theorem identify (i : Occ V E) : red u i = value u (source A i) :=
  (ring A).unique (red u) (same h) i (origin (source A i)) rfl

theorem bounded (v : V) : value u v ≤ b :=
  (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans_eq (row h (near (origin v) 3)))

theorem start : value u A.unit = b := by
  have h₁ : u (near (origin A.unit) 3) 1 = 0 := h.supported _ _ (by simp [graph,allowed,near])
  have h₂ : u (near (origin A.unit) 3) 2 = 0 := h.supported _ _ (by simp [graph,allowed,near])
  rw [value,red,← row h (near (origin A.unit) 3),h₁,h₂,Nat.add_zero]

end Decode

end Network

end QGCT.Gap.Cover.Spectrum
