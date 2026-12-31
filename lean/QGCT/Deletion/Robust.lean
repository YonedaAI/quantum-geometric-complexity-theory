module

public import QGCT.Deletion.Many

/-!
# Adversarial errors and erasures in the answers of clocked candidates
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
variable {k m c : ℕ} {F G : Set Word} {E : Finset Word} {x : Word}

/-- The failed check uses no observation in E. -/
def Outside (G : Set Word) (E : Finset Word) (x : Word) := x ∉ E ∧
  ((Thin x ∧ ¬(x ∈ G ↔ leaf x = true)) ∨
    ∃ y z, Split x y z ∧ y ∉ E ∧ z ∉ E ∧ ¬(x ∈ G ↔ y ∈ G ∨ z ∈ G))

theorem Outside.detect (h : Outside G E x) : Detects G x := by
  rcases h.2 with hl|⟨y,z,hs,_,_,hh⟩
  · exact Or.inl hl
  exact Or.inr ⟨y,z,hs,hh⟩

def Edits (F G : Set Word) (E : Finset Word) (m : ℕ) :=
  ∀ x : Word, x.length ≤ m → x ∉ E → (x ∈ F ↔ x ∈ G)

theorem untouched {a : List ℕ} (he : ∀ x ∈ region a, x ∉ E) (hg : Edits F G E m) (hx : x ∈ region a)
    (hm : x.length ≤ m) (hf : Detects F x) : Outside G E x := by
  have hn := he x hx
  have h := hg x hm hn
  refine ⟨hn,?_⟩
  rcases hf with ⟨ht,hf⟩|⟨y,z,hs,hf⟩
  · exact Or.inl ⟨ht,fun hh => hf (h.trans hh)⟩
  obtain ⟨hy,hz⟩ := hs.region hx
  have h1 := he y hy
  have h2 := he z hz
  refine Or.inr ⟨y,z,hs,h1,h2,fun hh => hf ?_⟩
  exact (h.trans hh).trans (or_congr (hg y (hs.1.length.le.trans hm) h1).symm
    (hg z (hs.2.1.length.le.trans hm) h2).symm)

def Resists (c b m : ℕ) := ∀ i : Fin c, ∀ E : Finset Word, E.card < b →
  ∀ G, Edits (base i.val) G E m → ∃ x : Word, x.length ≤ m ∧ Outside G E x

theorem Packed.resists (hp : Packed c k m) : Resists c (2^k) m := by
  intro i E hE G hG
  obtain ⟨t,ht⟩ := fresh_address E hE
  obtain ⟨x,hx,hm,hf⟩ := hp i t
  exact ⟨x,hm,untouched (a:=(List.ofFn t).map name) ht hG hx hm hf⟩

theorem Resists.hits {b : ℕ} (hr : Resists c b m) (hb : 0 < b) : ∀ i : Fin c, Hit i.val m := by
  intro i
  obtain ⟨x,hx,hh⟩ := hr i ∅ (by simpa using hb) (base i.val) (fun _ _ _ => Iff.rfl)
  exact ⟨x,hx,hh.detect⟩

theorem robust :
    YonedaAI.UniformGoal ↔ ∀ c k, ∃ m, Resists c (2^k) m := by
  constructor
  · intro h c k
    obtain ⟨m,hm⟩ := packed_iff.mp h c k
    exact ⟨m,hm.resists⟩
  intro h
  apply fixed_catalog.mpr
  intro c
  obtain ⟨m,hm⟩ := h c 0
  exact ⟨m,hm.hits (by norm_num)⟩

theorem finite_resistance (c k : ℕ) :
    ∃ d, ∀ m, d < cutoff sat m → Resists c (2^k) (m+37*k) := by
  obtain ⟨d,hd⟩ := finite_amplification c k
  exact ⟨d,fun _ h => (hd _ h).resists⟩
end QGCT.Deletion
