module

public import QGCT.Quantum.BasinSpan

/-!
# Which components can run over budget?

A block of b nodes takes at most b+1 reserved signals. The only
positive exceptions to a price of six per node have two to four
nodes and exactly b+1 direct inputs.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Basin

open QGCT.BooleanSemantics QGCT.Quantum.Switch

variable {m k t : ℕ} {C : Circuit signature (m*m) 1} {i j : Fin (m*m)}
  {g h r p q : Fin C.size} {P B : Finset (Fin C.size)}
  {A : Finset (Gain C (arcInputs m))}

open scoped Classical

open QGCT.Quantum.Frontier QGCT.Quantum.Ports QGCT.Quantum.Reclaim
open QGCT.Quantum.Pivotal (available)

open QGCT.Quantum.Promised (omitted Tags)
open QGCT.Quantum.Pivotal (crowded duplicate)

variable {w : Wire (m*m) C.size}
variable (f : Rigid A) (hm : 30 ≤ m)
  (hc : C.Computes interpretation (single (directedHamiltonian m)))


open QGCT.Quantum.Escape

open QGCT.Quantum.PinCut

open QGCT.Quantum.Tripod (inner)

variable {y z d s a b : Fin C.size} {l u : Fin (m*m)}
variable (ht : 2*(k+1)^t+2 < m)

abbrev block (A : Finset (Gain C (arcInputs m))) (k t : ℕ) :=
  piece C (inner A k t)

def cost (A : Finset (Gain C (arcInputs m))) (H : Finset (Fin C.size)) :=
  4*links C (directSet A) H + links C (reserved A) H

def terminals (A : Finset (Gain C (arcInputs m))) (k t : ℕ) :=
  (peaks C (inner A k t)).filter fun y => 6*(block A k t y).card < cost A (block A k t y)

lemma top (hy : y ∈ terminals A k t) : y ∈ peaks C (inner A k t) := (mem_filter.mp hy).1

lemma in_block (hy : y ∈ terminals A k t) : y ∈ block A k t y :=
  self (mem_filter.mp (top hy)).1

lemma latest (hy : y ∈ terminals A k t) (hg : g ∈ block A k t y) : g ≤ y :=
  (mem_filter.mp (top hy)).2 _ hg

lemma in_layer (hg : g ∈ block A k t y) : g ∈ Escape.layer A k t := (mem_sdiff.mp (piece_sub hg)).1

lemma not_reserved (hg : g ∈ block A k t y) : g ∉ reserved A := outside (layer_sub (in_layer hg))

lemma reserved_user (hy : y ∈ terminals A k t) (e : Feeds C y g) : g ∈ reserved A := by
  by_contra h
  have hg := stays (in_layer (in_block hy)) e h
  have h' : g ∈ inner A k t :=
    mem_sdiff.mpr ⟨hg,fun hd => (mem_filter.mp hd).2 y e⟩
  exact (before e).not_ge (latest hy (joined (in_block hy) h' (Or.inl e)))

lemma upper (hy : y ∈ peaks C (inner A k t)) :
    links C (reserved A) (block A k t y) ≤ (block A k t y).card+1 := by
  let H := block A k t y
  have hd : Disjoint (reserved A) H :=
    disjoint_left.mpr fun _ a b => not_reserved b a
  have hu : links C (reserved A) H + links C H H ≤ 2*H.card := by
    unfold links
    rw [← sum_add_distrib]
    calc
      _ ≤ ∑ _g ∈ H, 2 := by
        apply sum_le_sum
        intro g hg
        rw [slots,slots,← card_union_of_disjoint (hd.mono
          (filter_subset _ _) (filter_subset _ _)),← filter_union]
        exact slot_bound _ _
      _ = _ := by simp [mul_comm]
  have he : H.card ≤ links C H H+1 := connected (mem_filter.mp hy).1
  change links C (reserved A) H ≤ H.card+1
  omega

lemma direct_le (A : Finset (Gain C (arcInputs m))) (H : Finset (Fin C.size)) :
    links C (directSet A) H ≤ links C (reserved A) H := links_mono subset_union_left

lemma full (hy : y ∈ terminals A k t) :
    links C (directSet A) (block A k t y) = (block A k t y).card+1 ∧
      (block A k t y).card ≤ 4 := by
  have := upper (top hy)
  have := direct_le A (block A k t y)
  have hh := (mem_filter.mp hy).2
  unfold cost at hh
  have := card_pos.mpr ⟨y,in_block hy⟩
  omega

include f in
lemma lower (hy : y ∈ terminals A k t) : 2 ≤ (block A k t y).card := by
  by_contra! h
  have he : block A k t y = {y} := by
    exact eq_singleton_iff_unique_mem.mpr ⟨in_block hy,fun _ hg =>
      card_le_one.mp (by omega : (block A k t y).card ≤ 1) _ hg _ (in_block hy)⟩
  have hd := (full hy).1
  rw [he,links,sum_singleton,card_singleton] at hd
  have hm : y ∈ doubles A k t := mem_filter.mpr ⟨in_layer (in_block hy),by omega⟩
  obtain ⟨r,hr,er⟩ := Tripod.double_forward f hm
  exact not_reserved (joined (in_block hy) hr (Or.inl er)) (reserved_user hy er)

end QGCT.Quantum.Basin
