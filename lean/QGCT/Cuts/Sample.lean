module

public import QGCT.Cuts.Hit

/-!
# Bounding sums of row jumps by the cost of one experiment
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Cuts

open Locality

variable {n k : ℕ} {R A H U B M D : Finset (BitString n)} {x : BitString n}

def changePair (r : Row n) (H : Finset (BitString n)) (a : BitString n → Cell) :=
  change r H (fun y => (a y).1) (fun y => (a y).2)

def seen (r : Row n) (H : Finset (BitString n)) (ν : Law Cell) :=
  (drawPair H ν).mean (changePair r H)

theorem seen_pos (r : Row n) (H : Finset (BitString n)) (ν : Law Cell) :
    0 ≤ seen r H ν := Law.nonneg _ (fun _ => change_pos _ _ _ _)

theorem seen_budget {I : Type*} [Fintype I] (p : Model n I)
    (H : Finset (BitString n)) (ν : Law Cell) :
    ∑ i, seen (p.row i) H ν ≤ 3 := by
  unfold seen
  rw [← Law.sum _ univ (fun i => changePair (p.row i) H)]
  exact Law.le_const _ fun a => gate_budget p H _ _

theorem disjoint_events (hx : x ∈ U) (hu : U ⊆ R) {B' D' : Finset (BitString n)}
    (hb : B ⊆ U) (hd : D ∈ axes U x) (hb' : B' ⊆ U) (hd' : D' ∈ axes U x)
    {a : BitString n → Cell} (h : event R U x (B,D) a) (h' : event R U x (B',D') a) :
    (B,D) = (B',D') := by
  have hh (y) (hy : y ∈ R) : tag U x (B,D) y = tag U x (B',D') y :=
    (h _ hy).symm.trans (h' _ hy)
  refine Prod.ext ?_ (probe_inj hx hd hd' (fun y hy => congrArg Prod.snd (hh y (hu hy))))
  change B = B'
  ext y
  by_cases hz : y ∈ R
  · simpa [tag,flag] using congrArg Prod.fst (hh y hz)
  exact iff_of_false (fun he => hz (hu (hb he))) (fun he => hz (hu (hb' he)))

theorem read_event (r : Row n) (hr : r.points ⊆ R) (hb : B ⊆ U) (hd : D ∈ axes U x)
    {a : BitString n → Cell} (h : event R U x (B,D) a) :
    jump (amount r H) B D ≤ changePair r H a :=
  hit r H hr hb hd (fun y hy => congrArg Prod.fst (h y hy))
    (fun y hy => congrArg Prod.snd (h y hy))

theorem fair_bound (r : Row n) (hr : r.points ⊆ R) (hx : x ∈ R \ H) :
    ∑ B ∈ (R \ H).powerset, ∑ D ∈ axes (R \ H) x, jump (amount r H) B D ≤
      (2:ℝ)^(R.card+(R \ H).card) * seen r H fair := by
  let U := R \ H
  rw [← sum_product']
  apply Law.separate_scale _ _ (event R U x) (fun _ => change_pos _ _ _ _)
  · rintro ⟨B,D⟩ h ⟨B',D'⟩ h' a ha ha'
    obtain ⟨hb,hd⟩ := mem_product.mp h
    obtain ⟨hb',hd'⟩ := mem_product.mp h'
    exact disjoint_events hx sdiff_subset (mem_powerset.mp hb) hd (mem_powerset.mp hb') hd' ha ha'
  · rintro ⟨B,D⟩ h _ he
    obtain ⟨hb,hd⟩ := mem_product.mp h
    exact read_event r hr (mem_powerset.mp hb) hd he
  · exact fun _ _ => jump_nonneg _ _ _
  · positivity
  rintro ⟨B,D⟩ h
  exact (fair_coverage H R _ (tag_zero (mem_powerset.mp (mem_product.mp h).1) x D)).le

end QGCT.Cuts
