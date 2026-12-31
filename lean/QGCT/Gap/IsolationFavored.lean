module

public import QGCT.Gap.IsolationNegatives

/-!
# A zero-loss consequence of a cheap disjunction

A binary program saving a gate on top of an arbitrary
exterior lower bound would force every favored pinning
to lose no gate in the detector count.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {D : BitString n → Prop} {P : Scheme D} {f x y z : Wire n}
  {e : Vertex ⊕ Fin r ≃ Fin n} {R : BitString r → Prop}
  {i j l h : Vertex} {p q : Row} {s t a b : BitString r}

variable {B : First P f e}

variable {g : Wire r}

theorem frozen_probe (B : First P f e) (ht : P.Trimmed f) (hf : Shows e R f)
    (h : seven (clearAt p i) = false) (h' : seven (raise p i) = true) :
    Frozen e R p (B.node i) := by
  by_cases hp : seven p = true
  · exact frozen_live B ht hf (clear_only p i) (by rw [hp,h]; decide)
  exact frozen_live B ht hf (raise_only p i) (by rw [h']; exact hp)

def First.Last (B : First P f e) (l : Vertex) :=
  l ∈ selectors ∧ ∀ i ∈ selectors, P.rank (B.node i) ≤ P.rank (B.node l)

theorem First.last_exists (B : First P f e) : ∃ l, B.Last l :=
  selectors.exists_max_image (fun i => P.rank (B.node i)) ⟨3,by decide⟩

theorem frozen_favored (ht : P.Trimmed f) (hf : Shows e R f)
    (hc : B.early = selectors) (hl : B.Last l) (hi : i ∈ selectors)
    (hp : Favored l p) : Frozen e R p (B.node i) := by
  obtain ⟨hp,t,ht',htl,hf'⟩ := hp
  obtain ⟨w,hw,hn,hm⟩ := probe_neighbor l hl.1 i hi t ht' htl
  have hlate : B.Later i w := by
    refine ⟨B.separate ht hf hw,le_of_not_gt ?_⟩
    intro hr
    have hw' : w ∈ B.early :=
      mem_early.mpr ⟨_,edge_rev _ _ hw,Ne.symm (B.separate ht hf hw),hr.le⟩
    exact hn (hc ▸ hw')
  have fixed (q : Row) (hq : seven q = false) (hft : q t = false) (hf' : l = i ∨ q l = false) :
      Frozen e R q (B.node i) := by
    have hd := probe_rejected hq hft hf' hm
    have hg : seven (raise (raise q w) i) = true :=
      edge_on i w hw _ (by simp [raise]) (by simp [raise])
    exact (frozen_probe B ht hf hd hg).previous ht hlate (raise_only _ _)
  by_cases hv : l = i
  · exact fixed p hp hf' (Or.inl hv)
  have ha : B.Early i := mem_early.mp (hc.symm ▸ hi)
  have hb : B.Early l := mem_early.mp (hc.symm ▸ hl.1)
  have later : B.Later i l := ⟨fun he => hv (hb.unique ha ht hf he.symm),hl.2 _ hi⟩
  exact (fixed _ (clear_rejected hp l) (by simp [clearAt,hf'])
    (Or.inr (by simp [clearAt]))).previous ht later (clear_only p l)

theorem First.favored (ht : P.Trimmed f) (hf : Shows e R f)
    (hc : B.early = selectors) (hl : B.Last l) (hp : Favored l p) :
    ∀ w ∈ B.fixed, Frozen e R p w := by
  intro w hw
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
  exact frozen_favored ht hf hc hl (hc ▸ hi) hp

def Lower (g : Wire r) (b : ℕ) :=
  ∀ Q : Scheme (n:=r) (fun _ => False), Q.Trimmed g → b ≤ Q.gates.card

def Clean (P : Scheme D) (e : Vertex ⊕ Fin r ≃ Fin n) (R : BitString r → Prop) (l : Vertex) :=
  ∀ p, Favored l p → ∀ z ∈ P.gates, ∀ x ∈ P.args z, ∀ y ∈ P.args z,
    Frozen e R p z → Frozen e R p x → Frozen e R p y

variable {b₀ : ℕ}

theorem no_saving (B : First P (joined e g) e) (ht : P.Trimmed (joined e g))
    (hg : g (ground r) = false) (ha : ∃ a, g a = true)
    (h : Lower g b₀) (hc : P.gates.card < b₀ + 11) (hp : seven p = false)
    (hx : ∀ x ∈ B.fixed, Frozen e (Negative g) p x) :
    B.early = selectors ∧ losses (cofactor e g hg p) P = 0 := by
  obtain ⟨Q,hQ,hb⟩ := cofactor_compression hg ha ht hp
  have hs := h _ hQ
  have hh := joined_shows e hg
  have he := B.many ht hh
  have hu : B.early.card ≤ ∑ x ∈ coldSet (cofactor e g hg p) P, P.excess x := by
    rw [← B.size ht hh]
    have hs : B.fixed ⊆ coldSet (cofactor e g hg p) P :=
      fun _ hx' => mem_filter.mpr ⟨(Net.mem_forks.mp (B.forks ht hx')).1,hx _ hx'⟩
    apply le_trans _ (sum_le_sum_of_subset (f:=P.excess) hs)
    simpa using sum_le_sum (s:=B.fixed) (fun _ hx => Net.fork_excess (B.forks ht hx))
  exact ⟨B.three ht hh (by omega),by omega⟩

theorem clean_of_cheap (ht : P.Trimmed (joined e g))
    (hg : g (ground r) = false) (ha : ∃ a, g a = true)
    (h : Lower g b₀) (hc : P.gates.card < b₀ + 11) :
    ∃ l ∈ selectors, Clean P e (Negative g) l := by
  have hh := joined_shows e hg
  obtain ⟨B⟩ := first_exists hh ht
  obtain ⟨l,hl⟩ := B.last_exists
  have he := (no_saving B ht hg ha h hc (p:=ground 7) seven_zero (B.zero ht hh)).1
  refine ⟨l,hl.1,?_⟩
  intro p hp z hz x hx y hy hf hu
  have hb := (no_saving B ht hg ha h hc hp.1 (First.favored ht hh he hl hp)).2
  exact lossless hb hz hx hy hf hu

end QGCT.Gap.PairTests.Isolation
