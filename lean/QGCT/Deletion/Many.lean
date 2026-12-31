module

public import QGCT.Deletion.Packing

/-!
# A common horizon for disjoint families of local contradictions
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Deletion

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM Prefix

open Uniform.Search
variable {k c m : ℕ}

def Packed (c k m : ℕ) := ∀ i : Fin c, ∀ t : Fin k → Bool, At (List.ofFn t) i.val m

/-- All index changes are made before the length horizon is chosen. -/
theorem finite_amplification (c k : ℕ) :
    ∃ d, ∀ m, d < cutoff sat m → Packed c k (m + 37*k) := by
  let I := Fin c × (Fin k → Bool)
  have ha (a : I) : ∃ j, ∀ m, Hit j m → At (List.ofFn a.2) a.1.val (m + 37*k) := by
    simpa only [List.length_ofFn] using amplify (List.ofFn a.2) a.1.val
  choose j hj using ha
  let d := univ.sup (fun a => j a+1)
  refine ⟨d,fun m hm i t => ?_⟩
  have hl : j (i,t)+1 ≤ d := le_sup (f:=fun a => j a+1) (mem_univ _)
  exact hj (i,t) m ((cutoff_test _ _).mp hm ⟨j (i,t),hl⟩)

theorem packed_iff :
    YonedaAI.UniformGoal ↔ ∀ c k, ∃ m, Packed c k m := by
  constructor
  · intro h c k
    obtain ⟨d,hd⟩ := finite_amplification c k
    obtain ⟨m,hm⟩ := fixed_catalog.mp h d
    exact ⟨_,hd m ((cutoff_test d m).mpr hm)⟩
  intro h
  apply fixed_catalog.mpr
  intro c
  obtain ⟨m,hm⟩ := h c 0
  refine ⟨m,fun i => ?_⟩
  obtain ⟨x,_,hx,he⟩ := hm i Fin.elim0
  exact ⟨x,hx,he⟩

theorem address_injective {s t : Fin k → Bool} {x : Word}
    (hs : x ∈ sector (List.ofFn s)) (ht : x ∈ sector (List.ofFn t)) : s = t :=
  List.ofFn_injective (sector_unique hs ht (by simp))

theorem fresh_address (E : Finset Word) (he : E.card < 2^k) :
    ∃ t : Fin k → Bool, ∀ x ∈ sector (List.ofFn t), x ∉ E := by
  by_contra! hn
  have hh (t : Fin k → Bool) : ∃ x : E, x.val ∈ sector (List.ofFn t) := by
    obtain ⟨x,hx,hm⟩ := hn t
    exact ⟨⟨x,hm⟩,hx⟩
  choose f hf using hh
  have hi : Function.Injective f := by
    intro a b hab
    exact address_injective (hf a) (by rw [hab];exact hf b)
  have hb := Fintype.card_le_of_injective f hi
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Fintype.card_coe] at hb
  exact he.not_ge hb
end QGCT.Deletion
