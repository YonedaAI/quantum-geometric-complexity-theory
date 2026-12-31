module

public import QGCT.Cycles.SatCloudSwitch

/-!
# Pointwise certificate obstruction on all positive tag families

The marked label may vary arbitrarily with length. On every positive
input, failure to mix forces many distinct tags whose label has no
short certificate on raw input positions.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace CloudGeometry

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity

variable {n d p q k r : ℕ} {f : Word → Bool}


variable {m : ℕ} {A : Type*}

def Local (n k : ℕ) (g : Word → A) :=
  ∃ S : Finset (Fin n), S.card ≤ k ∧
    ∀ x y : Word, x.length = n → y.length = n →
      (∀ i ∈ S, x[i.val]? = y[i.val]?) → g x = g y

def Certificate (k : ℕ) (g : Word → A) (x : Word) :=
  ∃ S : Finset (Fin x.length), S.card ≤ k ∧
    ∀ y : Word, y.length = x.length →
      (∀ i ∈ S, x[i.val]? = y[i.val]?) → g x = g y

theorem Layout.ignored {F : BitString (k+1) → Word} (hF : Layout F)
    {S : Finset (Fin n)} (hs : S.card ≤ k) :
    ∃ j : Fin (k+1), ∀ u, ∀ i ∈ S, (F u)[i.val]? = (F (flip j u))[i.val]? := by
  choose a ha using hF
  have hsmall : (S.image (fun i => a i.val)).card < (univ : Finset (Fin (k+1))).card := by
    rw [card_univ,Fintype.card_fin]
    exact card_image_le.trans_lt (Nat.lt_succ_of_le hs)
  obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card hsmall
  refine ⟨j,fun u i hi => ha i.val _ _ ?_⟩
  exact (ite_eq_right (fun he => hj (mem_image.mpr ⟨_,hi,he⟩))).symm

theorem Local.missed {g : Word → A} (hg : Local n k g) {F : BitString (k+1) → Word}
    (hF : Layout F) (hl : ∀ u, (F u).length = n) :
    ∃ j : Fin (k+1), ∀ u, g (F (flip j u)) = g (F u) := by
  obtain ⟨S,hs,h⟩ := hg
  obtain ⟨j,hj⟩ := hF.ignored hs
  exact ⟨j,fun u => (h _ _ (hl _) (hl _) (hj u)).symm⟩

theorem flip_ne (j : Fin d) (u : BitString d) : flip j u ≠ u := by
  intro h
  have := congrFun h j
  simp [flip] at this

theorem Certificate.dark {x : Word} (hc : Certificate k f x)
    {F : BitString (k+1) → Word} (hF : Isolated F x) :
    NegativeColor f x.length (f x) := by
  obtain ⟨S,hs,h⟩ := hc
  obtain ⟨j,hj⟩ := hF.1.ignored hs
  refine ⟨_,hF.2.1 _,hF.2.2.2 _ (flip_ne j (on _)),(h _ (hF.2.1 _) ?_).symm⟩
  intro i hi
  simpa only [hF.2.2.1] using hj (on _) i hi

theorem tag_certificate {x : Word} {j : ℕ}
    (h : k < x.length * (4*x.length+9)) (hc : Certificate k f (tag x j)) :
    NegativeColor f (QGCT.Relay.width x.length) (f (tag x j)) := by
  obtain ⟨F,hF⟩ := tag_isolated x j h
  simpa only [tag_length] using hc.dark hF

theorem mixed_of_short {x : Word} (hp : x ∈ sat.language)
    (h : k < x.length * (4*x.length+9)) (hc : ∀ j, Certificate k f (tag x j)) (q : ℕ) :
    Mixed f x.length q :=
  mixed_of_reflection rfl hp (fun j => tag_certificate h (hc j)) q

theorem long_certificates (hm : 2 ≤ m) (h : ¬ Mixed f m q)
    (hk : k < m * (4*m+9)) {x : Word} (hx : x.length = m) (hp : x ∈ sat.language) :
    ∃ S : Finset ℕ, q < S.card ∧ ∀ j ∈ S, j < 2*q+1 ∧ ¬ Certificate k f (tag x j) := by
  obtain ⟨b,hb,hx'⟩ := (no_mixed_iff f hm q).mp h
  obtain ⟨c,hc⟩ := popular q (fun j => f (tag x j))
  have hn : c ≠ b := fun he => (hx' x hx hp).not_gt (by rwa [he] at hc)
  refine ⟨_,hc,fun j hj => ⟨mem_range.mp (mem_filter.mp hj).1,fun he => hn ?_⟩⟩
  obtain ⟨y,hy,hd,he'⟩ := tag_certificate (by rwa [hx]) he
  have hj' : f (tag x j) = c := (mem_filter.mp hj).2
  exact (he'.trans hj').symm.trans (hb y (by rwa [hx] at hy) hd)


/-- An AND or complemented AND occurs under a raw coordinate substitution.
Every off vertex is itself a rejected word. -/
def Peak (f : Word → Bool) (x : Word) (d : ℕ) :=
  ∃ F : BitString d → Word, Isolated F x ∧ ∀ u, f (F u) = f x ↔ u = on d

theorem no_mixed_peaks (hm : 2 ≤ m) (h : ¬ Mixed f m q)
    (hk : k < m * (4*m+9)) {x : Word} (hx : x.length = m) (hp : x ∈ sat.language) :
    ∃ S : Finset ℕ, q < S.card ∧ ∀ j ∈ S, j < 2*q+1 ∧ Peak f (tag x j) (k+1) := by
  obtain ⟨b,hb,hx'⟩ := (no_mixed_iff f hm q).mp h
  obtain ⟨c,hc⟩ := popular q (fun j => f (tag x j))
  have hn : c ≠ b := fun he => (hx' x hx hp).not_gt (by rwa [he] at hc)
  refine ⟨_,hc,fun j hj => ⟨mem_range.mp (mem_filter.mp hj).1,?_⟩⟩
  obtain ⟨F,hF⟩ := tag_isolated x j (k := k) (by rwa [hx])
  refine ⟨F,hF,fun u => ⟨fun he => ?_,by rintro rfl; rw [hF.2.2.1]⟩⟩
  by_contra hu
  exact hn ((he.trans (mem_filter.mp hj).2).symm.trans
    (hb _ (by rw [hF.2.1,tag_length,hx]) (hF.2.2.2 u hu)))

end CloudGeometry

end QGCT.Cycles
