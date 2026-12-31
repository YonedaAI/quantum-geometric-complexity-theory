module

public import QGCT.Masking.QueryTaggedScale

/-!
# Sharp support at the edit signal scale

The power comparison is uniform through a prescribed order. A single
monomial experiment detects every edit from a layer of size 2m choose m.
Up to polynomial factors, the matching support lower bound holds for
almost every such edit in almost every such layer.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Noise Filter
open scoped Classical

namespace Coherent.Tagged

open Coherent.Dense (distance)
open Coherent.Dense.Quadratic (Sparse bits)

variable {n m c d s t b q : ℕ} {M D T : ℕ → ℕ} {a : ℝ}
    {u v : BooleanFunction n} {W : Finset (BitString n)}

def Signal (W : Finset (BitString n)) (u v : BooleanFunction n) (m c : ℕ) :=
  ∃ q, 2^q ≤ overhead c * target n c m ∧
    ∃ F : Experiment (n+2) (c+1), Sparse F q (fun _ => 0) ∧
      ∀ E ∈ W.powersetCard m, gap n c m ≤ distance F c (table u v) (edit u v E)

theorem Uniform.signal (h : Uniform W u v m c (support n c m)) (hm : 0 < m) (hc : 0 < c) :
    Signal W u v m c := by
  obtain ⟨F,hF,he⟩ := h
  refine ⟨_,support_upper hc hm,F,hF,fun E hE => he (flipSet u E) ?_ ?_⟩
  · intro x hx
    apply (mem_powersetCard.mp hE).1
    by_contra hn
    simp [flipSet,hn] at hx
  exact (congrArg card (Table.difference_flip u E)).trans (mem_powersetCard.mp hE).2

def Matches (f g : BooleanFunction (n+2)) (c d m s B : ℕ) :=
  edits f g = 2*m ∧ Expensive f s ∧
  Controls f g c d ((B:ℝ) * Real.sqrt m / root n ^ (c+1)) ∧
  ∀ j ≥ c, ∀ r, 2*r ≤ d → ∀ F : Experiment (n+2) r,
    gap n c m ≤ distance F j g f →
    ∀ q p, Sparse F q p → target n c m ≤ (2^(c+1)*B)^2 * 2^bits r q p

def Sharp (n m c d t s G B : ℕ) :=
  2^c ≤ m ∧ 2*m ≤ 2^n ∧
  ∃ u v : BooleanFunction n, size (table u v) ≤ G ∧
    (∀ W, #W = 2*m → Signal W u v m c) ∧
    Almost (univ.powersetCard m) (t+t)
      (fun E => Matches (edit u v E) (table u v) c d m s B) ∧
    Almost (univ.powersetCard (2*m)) t (fun W => Almost (W.powersetCard m) t
      (fun E => Matches (edit u v E) (table u v) c d m s B))

theorem Family.sharp (h : Family univ u v m c d (t+t) b) (hc : 0 < c)
    (hm : 2^c ≤ m) (hn : 2*m ≤ 2^n) :
    Sharp n m c d t (level n b m) (price n d (t+t+1))
      (constant n d (order n d (t+t+1)) c) := by
  have hh : Almost (univ.powersetCard m) (t+t) (fun E =>
      Matches (edit u v E) (table u v) c d m (level n b m)
        (constant n d (order n d (t+t+1)) c)) := by
    apply h.almost.mono
    intro E hE he
    exact ⟨by rw [edited_count,(mem_powersetCard.mp hE).2],he⟩
  exact ⟨hm,hn,u,v,h.cheap,fun W hW =>
    (h.uniform W hW).signal (lt_of_lt_of_le (by positivity) hm) hc,hh,hh.restrict (by omega)⟩

theorem Interior.sharp (h : Interior M) (hc : 0 < c)
    (hd : PolynomiallyBounded D) (ht : PolynomiallyBounded T) :
    ∃ G B : ℕ → ℕ, PolynomiallyBounded G ∧ PolynomiallyBounded B ∧
      ∀ᶠ n in atTop, Sharp n (M n) c (D n + 2*(c+1)) (T n)
        (Tagged.level n (depth n (M n)) (M n)) (G n) (B n) := by
  let D' := fun n => D n + 2*(c+1)
  let T' := fun n => T n+T n
  have hd' : PolynomiallyBounded D' := by unfold D';fun_prop
  have ht' : PolynomiallyBounded T' := by unfold T';fun_prop
  have hu : PolynomiallyBounded (fun n => T' n+1) := by fun_prop
  refine ⟨_,_,price_poly hd' hu,constant_poly hd' (order_poly hd' hu) c,?_⟩
  filter_upwards [h.families hc hd' ht' (Eventually.of_forall fun n => by unfold D';omega),
    h.many (fun _ => 2^c) (by fun_prop), h.thin (fun _ => 2) (by fun_prop)] with n hn hm he
  obtain ⟨u,v,hf⟩ := hn
  exact hf.sharp hc hm he

theorem sharp (hc : 0 < c) (ha : 1 < a) (hl : a < 2)
    (hd : PolynomiallyBounded D) (ht : PolynomiallyBounded T) :
    ∃ (C : ℕ) (G B : ℕ → ℕ), 0 < C ∧ PolynomiallyBounded G ∧ PolynomiallyBounded B ∧
      ∀ᶠ n in atTop, ∃ s, ⌊a^n⌋₊ < C*(s+1) ∧
        Sharp n ⌊a^n⌋₊ c (D n + 2*(c+1)) (T n) s (G n) (B n) := by
  obtain ⟨G,B,hG,hB,hh⟩ := (geometric ha hl).sharp hc hd ht
  obtain ⟨C,hC,he⟩ := depth_linear ha hl
  refine ⟨8192*C,G,B,by positivity,hG,hB,?_⟩
  filter_upwards [hh,he,eventually_ge_atTop 3] with n hn h h'
  exact ⟨_,level_linear h' h,hn⟩

end Coherent.Tagged

end QGCT.Masking
