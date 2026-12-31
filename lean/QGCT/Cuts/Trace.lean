module

public import QGCT.Cuts.Affine

/-!
# Uniform probability of an affine trace by translation
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Cuts

open Locality

variable {n k : ℕ} {R A H U B M D : Finset (BitString n)} {x : BitString n}

open Masking.Rigidity Masking.Noise

def Match (R : Finset (BitString n)) (f g : BooleanFunction n) :=
  ∀ y ∈ R, f y = g y

instance wordNonempty (C : Code n) : Nonempty C.words := ⟨⟨_,C.zero⟩⟩

def draw (C : Code n) : Law C.words := Law.uniform _

theorem same_match (C : Code n) (R : Finset (BitString n)) (f g : C.words) :
    (draw C).prob (fun a => Match R a.val f.val) ≤
      (draw C).prob (fun a => Match R a.val g.val) := by
  let k : C.words := ⟨plus g.val f.val,C.closed g.property f.property⟩
  unfold draw
  rw [← Law.uniform_rename (C.shift k) (fun a => Match R a.val g.val)]
  apply Law.pr_le
  intro a ha y hy
  change (g.val y ^^ f.val y ^^ a.val y) = g.val y
  simp [ha y hy]

theorem trace_bound (C : Code n) (R : Finset (BitString n))
    (g : BooleanFunction n) (hg : g ∈ C.words) {α : Type*} [Fintype α] (key : C.words → α)
    (h : ∀ a b, key a = key b → Match R a.val b.val) :
    1 ≤ (Fintype.card α:ℝ) * (draw C).prob (fun a => Match R a.val g) := by
  apply Law.pigeon _ key
  intro a
  exact ((draw C).pr_le (fun b hb => h b a hb)).trans (same_match C R a ⟨g,hg⟩)

theorem trace_naive (C : Code n) (R : Finset (BitString n))
    (g : BooleanFunction n) (hg : g ∈ C.words) :
    1 ≤ (2:ℝ)^R.card * (draw C).prob (fun a => Match R a.val g) := by
  have hh := trace_bound C R g hg (fun a (y : ↥R) => a.val y.val)
    (fun _ _ he y hy => congrFun he ⟨y,hy⟩)
  simpa using hh

theorem trace_affine (hU : U ⊆ R) (hM : M ⊆ U) (x : BitString n)
    (g : BooleanFunction n) (hg : g ∈ inputs n) :
    1 ≤ (2:ℝ)^(R.card - M.card + (cutting (axes U x) M).card + 1) *
      (draw (affine n)).prob (fun a => Match R a.val g) := by
  have hw (a : (affine n).words) : Fits a.val U M x := a.property U M hM x
  unfold Fits at hw
  choose c w hh using hw
  let key := fun a : (affine n).words => ((fun y : ↥(R \ M) => a.val y.val), w a, c a)
  have hm (a b : (affine n).words) (h : key a = key b) : Match R a.val b.val := by
    simp only [key,Prod.mk.injEq] at h
    intro y hy
    by_cases h' : y ∈ M
    · apply zs_injective
      rw [hh a y h',hh b y h',h.2.1,h.2.2]
    exact congrFun h.1 ⟨y,mem_sdiff.mpr ⟨hy,h'⟩⟩
  have ht := trace_bound (affine n) R g (inputs_affine hg) key hm
  simpa [-Finset.mem_sdiff,card_sdiff_of_subset (hM.trans hU),pow_add,mul_assoc] using ht

end QGCT.Cuts
