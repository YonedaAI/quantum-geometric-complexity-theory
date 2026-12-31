module

public import QGCT.LinearRank.Rank

/-!
# Conditional rank costs of gates

A gate may reuse earlier variables freely. These inequalities remain valid
after fixing a background, changing the domain of the functions, or taking
a finite average. Projection freeness is kept separate, since the averaged
six-variable experiment does not have free projections.
-/

@[expose] public section

noncomputable section

namespace QGCT.LinearRank

open scoped Classical BigOperators
open Cslib Cslib.Circuits Finset
open Cslib.Circuits.Boolean (Op signature interpretation)

abbrev Table (W : Type*) := W → Bool
abbrev Tables (W : Type*) := Set (Table W)

variable {W V Ω : Type*} {p : Rank (Table W)} {b : ℝ}

def neg (f : Table W) : Table W := fun x => !(f x)
def meet (f g : Table W) : Table W := fun x => f x && g x
def join (f g : Table W) : Table W := fun x => f x || g x
def xor (f g : Table W) : Table W := fun x => f x ^^ g x

def gate (op : Op) (v : Fin (signature.Arity op) → Table W) : Table W :=
  fun x => interpretation op (fun i => v i x)

/-- Marginal rank cost at most `b` for any available gate. -/
structure GateBound (p : Rank (Table W)) (b : ℝ) : Prop where
  nonneg : 0 ≤ b
  step : ∀ (S : Tables W) (op : Op) (v : Fin (signature.Arity op) → Table W),
    (∀ i, v i ∈ S) → p.value (insert (gate op v) S) ≤ p.value S + b

namespace GateBound

theorem contract (h : GateBound p b) (Z : Tables W) : GateBound (p.contract Z) b := by
  refine ⟨h.nonneg, ?_⟩
  intro S op v hv
  have he := h.step (S ∪ Z) op v (fun i => Or.inl (hv i))
  simp only [Rank.contract_value, Rank.gain, Set.insert_union]
  linarith

theorem pull (h : GateBound p b) (x : W → V) :
    GateBound (p.pull (fun f : Table V => f ∘ x)) b := by
  refine ⟨h.nonneg, ?_⟩
  intro S op v hv
  rw [Rank.pull_value, Rank.pull_value, Set.image_insert_eq]
  exact h.step _ op (fun i => v i ∘ x) (fun i => Set.mem_image_of_mem _ (hv i))

theorem average [Fintype Ω] [Nonempty Ω] (P : Ω → Rank (Table W))
    (h : ∀ w, GateBound (P w) b) : GateBound (Rank.average P) b := by
  refine ⟨(h (Classical.arbitrary Ω)).nonneg, ?_⟩
  intro S op v hv
  have hs := Finset.expect_le_expect (s := univ) (fun w _ => (h w).step S op v hv)
  simpa only [Rank.average_value, Finset.expect_add_distrib, Finset.expect_const,
    Finset.univ_nonempty] using hs

variable (h : GateBound p b) {S : Tables W} {f g : Table W}

include h

theorem const (S : Tables W) (v : Bool) : p.gain {fun _ => v} S ≤ b := by
  rw [Rank.gain, Set.singleton_union, sub_le_iff_le_add']
  exact h.step S (.const v) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)

theorem not (hf : f ∈ S) : p.gain {neg f} S ≤ b := by
  rw [Rank.gain, Set.singleton_union, sub_le_iff_le_add']
  exact h.step S .not (fun _ => f) (fun _ => hf)

theorem and (hf : f ∈ S) (hg : g ∈ S) : p.gain {meet f g} S ≤ b := by
  rw [Rank.gain, Set.singleton_union, sub_le_iff_le_add']
  exact h.step S .and (fun i => if i.val = 0 then f else g)
    (fun _ => by split <;> assumption)

theorem or (hf : f ∈ S) (hg : g ∈ S) : p.gain {join f g} S ≤ b := by
  rw [Rank.gain, Set.singleton_union, sub_le_iff_le_add']
  exact h.step S .or (fun i => if i.val = 0 then f else g)
    (fun _ => by split <;> assumption)

theorem neg_le (S : Tables W) (f : Table W) :
    p.gain {neg f} S ≤ p.gain {f} S + b := by
  have h₀ := h.not (show f ∈ ({f} : Tables W) ∪ S from Or.inl rfl)
  exact (p.gain_triangle_cond _ {f} _).trans (by linarith)

theorem meet_le (S : Tables W) (f g : Table W) :
    p.gain {meet f g} S ≤ p.gain {f} S + p.gain {g} S + b := by
  let U := ({f} : Tables W) ∪ {g}
  have h₀ := h.and (show f ∈ U ∪ S from Or.inl (Or.inl rfl))
    (show g ∈ U ∪ S from Or.inl (Or.inr rfl))
  exact (p.gain_triangle_cond _ U S).trans (by
    have := p.gain_subadd {f} {g} S
    unfold U at *
    linarith)

theorem join_le (S : Tables W) (f g : Table W) :
    p.gain {join f g} S ≤ p.gain {f} S + p.gain {g} S + b := by
  let U := ({f} : Tables W) ∪ {g}
  have h₀ := h.or (show f ∈ U ∪ S from Or.inl (Or.inl rfl))
    (show g ∈ U ∪ S from Or.inl (Or.inr rfl))
  exact (p.gain_triangle_cond _ U S).trans (by
    have := p.gain_subadd {f} {g} S
    unfold U at *
    linarith)

theorem xor_le (hf : f ∈ S) (hg : g ∈ S) : p.gain {xor f g} S ≤ 4 * b := by
  have he : xor f g = meet (join f g) (neg (meet f g)) := by
    funext x
    simp only [xor, meet, join, neg]
    cases f x <;> cases g x <;> rfl
  rw [he]
  exact (h.meet_le _ _ _).trans (by linarith [h.or hf hg, h.and hf hg, h.neg_le S (meet f g)])

theorem mux_le {c : Table W} (hc : c ∈ S) (f g : Table W) :
    p.gain {fun x => if c x then f x else g x} S ≤ p.gain {f} S + p.gain {g} S + 4 * b := by
  have he : (fun x => if c x then f x else g x) = join (meet c f) (meet (neg c) g) := by
    funext x
    unfold join meet neg
    cases c x <;> simp
  rw [he]
  have hz := p.gain_zero (Set.singleton_subset_iff.mpr hc)
  exact (h.join_le _ _ _).trans (by linarith [h.meet_le S c f, h.meet_le S (neg c) g, h.not hc])

end GateBound

end QGCT.LinearRank
