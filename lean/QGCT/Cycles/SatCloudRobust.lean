module

public import QGCT.Cycles.SatCloudBinomial

/-!
# Monochromatic families from every parity error budget

If both colors occur on negative rows, use the larger positive class.
If only one occurs, the entire error set against one orientation of
parity is available in that class.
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


namespace PolynomialPanel

def positiveClass (v : BitString d → Bool) (b : Bool) :=
  (odds d).filter fun u => v u = b

theorem class_sum (v : BitString d → Bool) (b : Bool) :
    (positiveClass v b).card + (positiveClass v (!b)).card = (odds d).card := by
  have he (u) : v u = !b ↔ v u ≠ b := by cases v u <;> cases b <;> decide
  simpa only [positiveClass,he] using
    card_filter_add_card_filter_not (s := odds d) (fun u => v u = b)

def Orthogonal (F : BitString d → Word) (n : ℕ) :=
  ∀ u v w, Relay.row n (F u) w = true → Relay.row n (F v) w = true → u = v

theorem class_cloud {F : BitString d → Word} (hl : ∀ u, (F u).length = n)
    (hp : ∀ u, F u ∈ sat.language ↔ bitParity u = true)
    (ho : Orthogonal F n) {b : Bool} (hb : NegativeColor f n b) :
    Nonempty (Cloud f n (positiveClass (f ∘ F) b).card) := by
  let S := positiveClass (f ∘ F) b
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  obtain ⟨x,hx,hd,he⟩ := hb
  refine ⟨⟨x,fun i => F (e i).val,hx,fun _ => hl _,hd,fun i => (hp _).mpr ?_,
    fun i => Eq.trans (mem_filter.mp (e i).property).2 he.symm,?_⟩⟩
  · exact (mem_filter.mp (mem_filter.mp (e i).property).1).2
  intro i j w hi hj
  exact e.injective (Subtype.ext (ho _ _ _ hi hj))

theorem dense {F : BitString d → Word} (hl : ∀ u, (F u).length = n)
    (hp : ∀ u, F u ∈ sat.language ↔ bitParity u = true)
    (ho : Orthogonal F n) (hF : Layout F) (h : Threshold f n k)
    (hd : k+2*r < d) {M : ℕ} (hs : M < (ball d r).card)
    (hh : 2*M < (odds d).card) :
    ∃ z > M, Nonempty (Cloud f n z) := by
  by_contra hn
  have hc (b : Bool) (hb : NegativeColor f n b) : (positiveClass (f ∘ F) b).card ≤ M :=
    le_of_not_gt fun he => hn ⟨_,he,class_cloud hl hp ho hb⟩
  let v : BitString d := fun _ => false
  let b := f (F v)
  have hb : NegativeColor f n b := ⟨_,hl v,mt (hp _).mp (by
    have hv : bitParity v = false := (sum_eq_zero (fun _ _ => rfl) : (∑ i, v i) = 0)
    rw [hv];decide),rfl⟩
  have hu := hc b hb
  have he (y : Word) (hy : y.length = n) (hy' : y ∉ sat.language) : f y = b := by
    by_contra hw
    have ht := hc (!b) ⟨y,hy,hy',Bool.eq_not_of_ne hw⟩
    have := class_sum (f ∘ F) b
    omega
  have ht : mistakes (f ∘ F) b ⊆ positiveClass (f ∘ F) b := by
    intro u hu'
    have ha := (mem_filter.mp hu').2
    simp only [Function.comp_apply] at ha
    have hv : bitParity u = true := by
      by_contra hno
      rw [he _ (hl u) (mt (hp _).mp hno),Bool.eq_false_iff.mpr hno] at ha
      simp at ha
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hv⟩,?_⟩
    rw [hv] at ha
    change f (F u) = b
    have hx : f (F u) = !(!b) := Bool.eq_not_of_ne (by simpa using ha)
    simpa using hx
  exact hs.not_ge ((mistake_bound hF hl h hd b).trans ((card_le_card ht).trans hu))


theorem choose_le_ball (d r : ℕ) : d.choose r ≤ (ball d r).card := by
  have h : powersetCard r (univ : Finset (Fin d)) ⊆ ball d r := by
    intro S hs
    exact mem_filter.mpr ⟨mem_univ _,(mem_powersetCard.mp hs).2.le⟩
  simpa using card_le_card h

theorem robust {F : BitString d → Word} (hl : ∀ u, (F u).length = n)
    (hp : ∀ u, F u ∈ sat.language ↔ bitParity u = true)
    (ho : Orthogonal F n) (hF : Layout F) (h : Threshold f n k)
    (hd : k+2*r < d) {M : ℕ} (hs : 4*M*r.factorial < (d+1-r)^r) :
    ∃ z > M, Nonempty (Cloud f n z) := by
  have hl' := Nat.pow_sub_le_descFactorial d r
  rw [Nat.descFactorial_eq_factorial_mul_choose,mul_comm] at hl'
  have hh := Nat.lt_of_mul_lt_mul_right (hs.trans_le hl')
  have hu := hh.trans_le (Nat.choose_le_two_pow d r)
  have he := odds_card (d := d) (by omega)
  exact dense hl hp ho hF h hd ((show M < d.choose r by omega).trans_le
    (choose_le_ball ..)) (by omega)

theorem panel_obstruction {F : BitString d → Word} {e : ℕ} (ha : Assisted f e)
    (hl : ∀ u, (F u).length = n)
    (hp : ∀ u, F u ∈ sat.language ↔ bitParity u = true)
    (ho : Orthogonal F n) (hF : Layout F) (h : Threshold f n k)
    (hs : 4*(36*(n+1)^(e*2))*r.factorial < (d+1-r)^r) :
    d ≤ k+2*r := by
  by_contra! hh
  obtain ⟨_,hz,⟨C⟩⟩ := robust hl hp ho hF h hh hs
  exact hz.not_ge (C.bound ha)

end PolynomialPanel

end CloudGeometry

end QGCT.Cycles
