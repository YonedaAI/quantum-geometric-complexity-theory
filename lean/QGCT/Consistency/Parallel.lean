module

public import QGCT.Consistency.Matching

/-!
# Simultaneous restriction of the actual semantic gate set

Each chosen input is fixed to a bit absorbing its designated
reader. Every gate in its triple therefore has a constant
argument after all assignments are imposed together. Disjointness
makes these savings additive even for extensively shared DAGs.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Pruning

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset
open QGCT.Gap.Slices.Full

variable {n m k r : ℕ} {i j : Fin n} {s b : Bool} {A B : Finset (Fin n)}
  {u v f : Bit n} {x y : BitString n} {D : Finset (Node n)} {g h : Node n}


def setBits (A : Finset (Fin n)) (w x : BitString n) : BitString n :=
  fun i => if i ∈ A then w i else x i

def Survives (f : Bit n) (A : Finset (Fin n)) (r : ℕ) :=
  ∀ B ⊆ A, Spread r B → ∀ w, Pairs (f ∘ setBits B w) (A \ B)

theorem restrict (hf : f ∈ Span (basis n) D) (A : Finset (Fin n)) (w : BitString n) :
    f ∘ setBits A w ∈ Span (basis n) (project D (setBits A w)) := by
  let τ := setBits A w
  intro S hs
  change f ∈ {v | v ∘ τ ∈ S}
  apply hf
  constructor
  · intro v hv
    change v ∘ τ ∈ S
    apply hs.start
    rcases hv with hv|⟨a,rfl⟩
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      by_cases hi : i ∈ A
      · exact Or.inr ⟨w i,funext fun x => by simp [τ,setBits,primary,hi]⟩
      rw [show primary i ∘ τ = primary i by ext; simp [τ,setBits,primary,hi]]
      exact Or.inl (mem_image_of_mem _ (mem_univ _))
    exact Or.inr ⟨a,rfl⟩
  intro g hg h
  change g.out ∘ τ ∈ S
  rw [← Node.out_map]
  have hm (v) (hv : v ∈ (g.map τ).args) : v ∈ S := by
    rw [Node.args_map] at hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    exact h u hu
  by_cases he : g ∈ lost D τ
  · obtain ⟨u,hu,hf'⟩ := (mem_filter.mp he).2
    have hu' : u ∘ τ ∈ (g.map τ).args := by
      rw [Node.args_map]
      exact mem_image_of_mem _ hu
    exact (simplify hu' hf').elim (fun hs' => hs.start _ (Or.inr hs')) (hm _)
  exact hs.step _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨hg,he⟩)) hm

variable {T : Finset (Node n)} {t : Fin n → Finset (Node n)}

theorem Triple.force (h : Triple D i T) :
    ∃ a : Bool, ∀ τ : BitString n → BitString n, (∀ x, τ x i = a) → T ⊆ lost D τ := by
  obtain ⟨g,hg,hi,hu⟩ := h.cover
  have he : ∃ a : Bool, ∀ τ : BitString n → BitString n, (∀ x, τ x i = a) →
      Forced τ g.out := by
    rcases describe hi with rfl|⟨s,v,hp⟩
    · exact ⟨false,fun τ ht => ⟨true,funext fun x => congrArg Bool.not (ht x)⟩⟩
    exact ⟨s,fun τ ht => ⟨s,funext fun x => by simp [hp.2,join,primary,ht]⟩⟩
  obtain ⟨a,ha⟩ := he
  refine ⟨a,fun τ ht b hb => ?_⟩
  rcases mem_union.mp (hu hb) with h|h
  · have hf : Forced τ (primary i) := ⟨a,funext ht⟩
    exact hf.lost (mem_filter.mp h).1 (mem_filter.mp h).2
  exact (ha τ ht).lost (mem_filter.mp h).1 (mem_filter.mp h).2

theorem simultaneous (hf : f ∈ Span (basis n) D)
    (ht : ∀ i ∈ B, Triple D i (t i)) (hc : Compatible r t B)
    (hs : Survives f A r) (hb : B ⊆ A) :
    2*A.card+B.card ≤ D.card + 2 := by
  choose! w hw using fun i hi => (ht i hi).force
  let τ := setBits B w
  have hu : B.biUnion t ⊆ lost D τ := by
    intro g hg
    obtain ⟨i,hi,hg⟩ := mem_biUnion.mp hg
    exact hw i hi τ (fun _ => ite_eq_left hi) hg
  have hn : (B.biUnion t).card = 3*B.card := by
    rw [card_biUnion hc.2]
    exact (sum_congr rfl fun i hi => (ht i hi).size).trans (by simp [mul_comm])
  have := card_le_card hu
  have : 2*(A \ B).card ≤ (project D τ).card + 2 := residual (restrict hf B w) (hs B hb hc.1 w)
  have := project_card D τ
  have := card_sdiff_add_card_eq_card hb
  omega

end QGCT.Consistency.Pruning
