module

public import QGCT.Gap.ExactOrDichotomy

/-!
# Two-sided responses at the first repeated wires

Across the whole negative background, toggling a designated
coordinate changes its carrier and every vertex on its unique
path. This persists at the favored pinnings.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.ExactOr

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

open Certificate
open QGCT.Masking (shift)
variable {D : BitString n → Prop} {P : Scheme D} {f x y z u v w : Wire n}
  {A : Book n} {G : Finset (Wire n)} {ρ σ : Slice n r}
  {e : Vertex ⊕ Fin r ≃ Fin n} {g : Wire r} {hg : g (ground r) = false}
  {R : BitString r → Prop} {a b : BitString r} {p q : Row} {i j l : Vertex}

variable {B : First P f e}

def Responsive (e : Vertex ⊕ Fin r ≃ Fin n) (R : BitString r → Prop) (p : Row)
    (i : Vertex) (x : Wire n) :=
  ∀ a, R a → x (install e (clearAt p i) a) ≠ x (install e (raise p i) a)

theorem toggle (p : Row) (i : Vertex) : Along i (clearAt p i) (raise p i) := by
  intro j hh
  by_contra hn
  simp [clearAt,raise,hn] at hh

theorem clear_eq (h : p i = false) : clearAt p i = p := by
  funext j
  by_cases hn : j = i
  · subst j; simp [clearAt,h]
  simp [clearAt,hn]

theorem raise_eq (h : p i = true) : raise p i = p := by
  funext j
  by_cases hn : j = i
  · subst j; simp [raise,h]
  simp [raise,hn]

theorem Responsive.before (h : Responsive e R p i z)
    (hx : Trail P (e (.inl i)) x) (hu : P.Unique x z) :
    Responsive e R p i x :=
  fun a ha => hx.inherited hu (install_along e a (toggle p i)) (h a ha)

theorem Responsive.frozen (h : Responsive e R p i x)
    (hx : Trail P (e (.inl i)) x) (h₀ : R (ground r)) : Frozen e R p x := by
  intro a ha
  have hu := install_along e a (toggle p i)
  have hv := install_along e (ground r) (toggle p i)
  cases he : p i with
  | false =>
    have h' := hx.orient hu hv (h a ha) (h _ h₀) (by simp)
    rwa [clear_eq he] at h'
  | true =>
    have h' := hx.orient hu.symm hv.symm (h a ha).symm (h _ h₀).symm (by simp)
    rwa [raise_eq he] at h'

theorem Responsive.previous (hq : Responsive e R q i (B.node i)) (ht : P.Trimmed f)
    (hl : B.Later i j) (hp : Along j p q) : Responsive e R p i (B.node i) := by
  have hh : Along j (clearAt p i) (clearAt q i) := by
    intro t h
    exact hp t (fun he => h (by simp [clearAt,he]))
  have hv : Along j (raise p i) (raise q i) := by
    intro t h
    exact hp t (fun he => h (by simp [raise,he]))
  intro a ha
  rw [hl.ignore ht hh,hl.ignore ht hv]
  exact hq _ ha

theorem responsive_probe (B : First P f e) (ht : P.Trimmed f) (hf : Shows e R f)
    (h : seven (clearAt p i) = false) (h' : seven (raise p i) = true) :
    Responsive e R p i (B.node i) := by
  intro a ha
  exact (B.path i).root ht (install_along e a (toggle p i))
    (by rw [hf.eq _ ha,hf.eq _ ha,h,h']; decide)

theorem responsive_zero (ht : P.Trimmed f) (hf : Shows e R f) (hi : B.Early i) :
    Responsive e R (ground 7) i (B.node i) := by
  obtain ⟨j,hj,hl⟩ := hi
  have h : seven (clearAt (point j) i) = false := by
    rw [clear_eq (show point j i = false by simp [point,local_pair_ne _ _ hj])]
    exact seven_unit j
  have h' : seven (raise (point j) i) = true := by
    rw [raise_point,lines_reverse]
    exact hj
  exact (responsive_probe B ht hf h h').previous ht hl
    (by intro a ha; simpa [ground,point] using ha)

theorem responsive_favored (ht : P.Trimmed f) (hf : Shows e R f)
    (hc : B.early = selectors) (hl : B.Last l) (hi : i ∈ selectors)
    (hp : Favored l p) : Responsive e R p i (B.node i) := by
  obtain ⟨hp,t,ht',htl,hf'⟩ := hp
  obtain ⟨w,hw,hn,hm⟩ := probe_neighbor l hl.1 i hi t ht' htl
  have hlate : B.Later i w := by
    refine ⟨B.separate ht hf hw,le_of_not_gt ?_⟩
    intro hr
    have hw' : w ∈ B.early :=
      mem_early.mpr ⟨_,edge_rev _ _ hw,Ne.symm (B.separate ht hf hw),hr.le⟩
    exact hn (hc ▸ hw')
  have fixed (q : Row) (hq : seven q = false) (hft : q t = false) (hf' : l = i ∨ q l = false) :
      Responsive e R q i (B.node i) := by
    have hd := probe_rejected hq hft hf' hm
    have hg : seven (raise (raise q w) i) = true :=
      edge_on i w hw _ (by simp [raise]) (by simp [raise])
    exact (responsive_probe B ht hf hd hg).previous ht hlate (raise_only _ _)
  by_cases hv : l = i
  · exact fixed p hp hf' (Or.inl hv)
  have ha : B.Early i := mem_early.mp (hc.symm ▸ hi)
  have hb : B.Early l := mem_early.mp (hc.symm ▸ hl.1)
  have later : B.Later i l := ⟨fun he => hv (hb.unique ha ht hf he.symm),hl.2 _ hi⟩
  exact (fixed _ (clear_rejected hp l) (by simp [clearAt,hf'])
    (Or.inr (by simp [clearAt]))).previous ht later (clear_only p l)

end QGCT.Gap.PairTests.Isolation.ExactOr
