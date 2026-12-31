module

public import QGCT.Gap.SpectrumEqual

/-!
# Addition is enforced at both endpoints of the free-color edge

The two blue-red edges at the intermediate vertex have
complementary weights. Comparing red at the two saturated
degree-three vertices gives the required sum.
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

namespace Decode

variable (h : (graph A).Coloring b u)
include h

theorem flip (e : E) : u (far e 1) 0 = u (near (slot e 1) 4) 2 := by
  have ht := h.capacity (gate e 2) 0
  have hu := h.capacity (gate e 2) 2
  rw [at_flip] at ht hu
  have := row h (far e 1)
  have := row h (near (slot e 1) 4)
  have hz : u (near (slot e 1) 4) 1 = 0 := h.supported _ _ (by simp [graph,allowed,near])
  have hw : u (far e 1) 1 = 0 := h.supported _ _ (by simp [graph,allowed,far])
  omega

theorem balance (e : E) :
    u (near (slot e 0) 3) 0 + u (far e 1) 0 = u (near (slot e 2) 3) 0 := by
  have a₀ := h.capacity (gate e 0) 0
  have a₁ := h.capacity (gate e 0) 1
  have a₂ := h.capacity (gate e 0) 2
  have b₀ := h.capacity (gate e 1) 0
  have b₁ := h.capacity (gate e 1) 1
  have b₂ := h.capacity (gate e 1) 2
  rw [at_a] at a₀ a₁ a₂
  rw [at_b] at b₀ b₁ b₂
  have := row h (near (slot e 0) 3)
  have := row h (near (slot e 2) 3)
  have := row h (near (slot e 1) 5)
  have := row h (far e 1)
  have := row h (far e 0)
  have hz : u (near (slot e 1) 5) 0 = 0 := h.supported _ _ (by simp [graph,allowed,near])
  omega

theorem addition (e : E) :
    value u (A.x e) + value u (A.y e) = value u (A.z e) := by
  have hx : red u (slot e 0) = value u (A.x e) := identify h _
  have hy : red u (slot e 1) = value u (A.y e) := by
    simpa [source,slot] using identify h (slot e 1)
  have hz : red u (slot e 2) = value u (A.z e) := by
    simpa [source,slot] using identify h (slot e 2)
  rw [← hx,← hy,← hz,(point_q h (slot e 1)).2,← flip h]
  exact balance h e

theorem accepts : A.Accepts b := ⟨value u,bounded h,start h,addition h⟩

end Decode

end Network

end QGCT.Gap.Cover.Spectrum
