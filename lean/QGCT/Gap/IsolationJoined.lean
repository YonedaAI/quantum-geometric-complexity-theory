module

public import QGCT.Gap.IsolationFavored

/-!
# Eleven additional binary gates for a disjunction

A lower bound for an arbitrary nonconstant exterior
readout increases by eleven under an independent
seven-bit disjunction. No assumption on the essential
support or the singleton values of the readout is needed.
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

def Ignores (e : Vertex ⊕ Fin r ≃ Fin n) (R : BitString r → Prop) (l : Vertex) (x : Wire n) :=
  ∀ p q, Favored l p → Favored l q → ∀ a, R a →
    x (install e p a) = x (install e q a)

def Concentrated (e : Vertex ⊕ Fin r ≃ Fin n) (R : BitString r → Prop) (l : Vertex) (x : Wire n) :=
  ∀ p, Favored l p → Frozen e R p x

theorem Ignores.fixed (h₀ : R (ground r)) (h : Ignores e R l x) (hp : Favored l p)
    (hf : Frozen e R p x) : Concentrated e R l x := by
  intro q hq a ha
  rw [h _ _ hq hp _ ha,hf _ ha,h _ _ hp hq _ h₀]

theorem Concentrated.attains (h : Concentrated e R l x) (hh : ¬ Ignores e R l x)
    (β : Bool) : ∃ p, Favored l p ∧ ∀ a, R a → x (install e p a) = β := by
  unfold Ignores at hh
  push Not at hh
  obtain ⟨p,q,hp,hq,a,ha,hn⟩ := hh
  by_cases he : x (install e p a) = β
  · exact ⟨p,hp,fun b hb => (h _ hp _ hb).trans ((h _ hp _ ha).symm.trans he)⟩
  exact ⟨q,hq,fun b hb =>
    (h _ hq _ hb).trans ((h _ hq _ ha).symm.trans (other_value hn he))⟩

theorem fixed_control (h₀ : R (ground r)) (hc : Clean P e R l) (hz : z ∈ P.gates)
    (hx : x ∈ P.args z) (hh : ¬ Ignores e R l x) (hf : Concentrated e R l x)
    (hy : y ∈ P.args z) (hi : Ignores e R l y) : Concentrated e R l y := by
  obtain ⟨β,hβ⟩ := stops hz hx
  obtain ⟨p,hp,h⟩ := hf.attains hh β
  have hg : Frozen e R p z := fun a ha => hβ _ _ (h a ha) (h _ h₀)
  exact hi.fixed h₀ hp (hc _ hp _ hz _ hx _ hy hg (hf _ hp))

theorem local_dichotomy (hc : Clean P e R l) (h₀ : R (ground r)) (hw : x ∈ P.all) :
    Ignores e R l x ∨ Concentrated e R l x := by
  by_contra hn
  let T := P.all.filter (fun w => ¬ (Ignores e R l w ∨ Concentrated e R l w))
  obtain ⟨z,hz,hm⟩ := T.exists_min_image P.rank ⟨x,mem_filter.mpr ⟨hw,hn⟩⟩
  obtain ⟨hz',h⟩ := mem_filter.mp hz
  apply h
  rcases P.mem_all.mp hz' with hi|hg
  · obtain ⟨i,rfl⟩ := mem_base.mp hi
    obtain ⟨j,rfl⟩ := e.surjective i
    cases j with
    | inl j => exact Or.inr (by intro p _ a _; simp [source])
    | inr j => exact Or.inl (by intro p q _ _ a _; simp [source])
  have ih (y) (hy : y ∈ P.args z) : Ignores e R l y ∨ Concentrated e R l y := by
    by_contra hn
    exact (P.lower hg hy).not_ge (hm y (mem_filter.mpr ⟨P.source hg hy,hn⟩))
  by_cases ha : ∀ x ∈ P.args z, Ignores e R l x
  · exact Or.inl (fun p q hp hq a hh => same hg (fun y hy => ha y hy _ _ hp hq _ hh))
  push Not at ha
  obtain ⟨w,hw',hh⟩ := ha
  have hf := (ih _ hw').resolve_left hh
  have he (y) (hy : y ∈ P.args z) : Concentrated e R l y :=
    (ih _ hy).elim (fixed_control h₀ hc hg hw' hh hf hy) id
  exact Or.inr (fun p hp a ha => same hg (fun y hy => he _ hy p hp _ ha))


def favoredSlice (e : Vertex ⊕ Fin r ≃ Fin n) (l : Vertex) : Slice n 7 :=
  {showSlice e with dark := Favored l, zero := favored_zero l}

theorem favored_excess (ht : P.Trimmed f) (hf : Shows e R f) (hl : l ∈ selectors) :
    4 ≤ ∑ x ∈ liveSet (favoredSlice e l) P, P.excess x := by
  have hh : f ∘ (favoredSlice e l).map = seven := funext (hf.eq _ hf.starting)
  have hd (s) (hs : (favoredSlice e l).dark s) : f ((favoredSlice e l).map s) = false :=
    (congrFun hh s).trans hs.1
  have ha : ∃ s, f ((favoredSlice e l).map s) = true :=
    ⟨pair 6 3,(congrFun hh _).trans (by decide)⟩
  obtain ⟨g,hg,Q,hQ,hb⟩ := detector _ ht hd ha
  rw [hh] at hg
  have hp := promise_lower l hl _ hg _ hQ
  have hc := charges (favoredSlice e l) P
  omega

theorem isolated (hg : g (ground r) = false) (hc : Clean P e (Negative g) l) :
    liveSet (favoredSlice e l) P ⊆ coldSet (cofactor e g hg (ground 7)) P := by
  intro x hx
  obtain ⟨hw,hh⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hw,?_⟩
  rcases local_dichotomy hc hg hw with hi|hk
  · exact (hh (fun p hp => hi p _ hp (favored_zero _) _ hg)).elim
  exact hk _ (favored_zero _)

theorem joined_lower (hg : g (ground r) = false) (ha : ∃ a, g a = true)
    (ht : P.Trimmed (joined e g)) {b₀ : ℕ} (h : Lower g b₀) :
    b₀ + 11 ≤ P.gates.card := by
  by_contra! hh
  obtain ⟨l,hl,hc⟩ := clean_of_cheap ht hg ha h hh
  have he := (favored_excess ht (joined_shows e hg) hl).trans
    (sum_le_sum_of_subset (f:=P.excess) (isolated hg hc))
  obtain ⟨Q,hQ,hb⟩ := cofactor_compression hg ha ht (p:=ground 7) seven_zero
  have hs := h _ hQ
  omega

end QGCT.Gap.PairTests.Isolation
