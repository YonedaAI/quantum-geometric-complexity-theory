module

public import QGCT.Cycles.SatCloudWeighted

/-!
# Tagged majorities and the parity error set

The same negative color on the entire slice forces every score error
to land on a positive row. If the low-order monomial ball occupies a
quarter of the cube, summing the unavoidable errors over tags rules
out all strict majorities at once.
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

variable {m : ℕ}

def probe (p q : ℕ) (u : BitString d) := panel p q (fun _ => true) u

theorem probe_layout (p q d : ℕ) (hd : 0 < d) :
    Layout (fun u : BitString d => probe p q u) := by
  cases d with
  | zero => omega
  | succ d =>
    let A := encCNF (chain (fun _ : Fin (d+1) => true)) ++ encCNF (filler p q)
    change Layout (fun u => A ++ encCNF (entries u))
    refine append_layout (constant_layout A d) ?_ (n := A.length) (fun _ => rfl)
    unfold entries
    apply series_layout (m := unitSize (d+1))
    · exact fun i => ⟨i,fun _ _ h => congrArg (atom _ ·) h⟩
    intro u i
    rw [atom_length,data_length]
    rfl

theorem tagged_layout {F : BitString d → Word} (hF : Layout F)
    (hl : ∀ u, (F u).length = m) (hd : 0 < d) (j : ℕ) :
    Layout (fun u => tag (F u) j) := by
  simp only [tag,hl]
  cases d with
  | zero => omega
  | succ d =>
    let x := encCNF (locks m j)
    exact append_layout (constant_layout x d) hF (n := x.length) (fun _ => rfl)

def odds (d : ℕ) := univ.filter fun u : BitString d => bitParity u = true

theorem odds_card (hd : 0 < d) : (odds d).card * 2 = 2^d := by
  let j : Fin d := ⟨0,hd⟩
  let even := univ.filter fun u : BitString d => ¬ bitParity u = true
  have he : (odds d).card = even.card := by
    apply card_bij' (fun u _ => flip j u) (fun u _ => flip j u)
    · simp [odds,even,parity_flip]
    · simp [odds,even,parity_flip]
    · exact fun u _ => flip_twice j u
    exact fun u _ => flip_twice j u
  have h : (odds d).card + even.card = 2^d := by
    simpa only [odds,even,card_univ,BitString,Fintype.card_fun,Fintype.card_bool,
      Fintype.card_fin] using card_filter_add_card_filter_not (s := univ)
        (fun u : BitString d => bitParity u = true)
  omega

theorem count_errors {F : BitString d → Word}
    (hl : ∀ u, (F u).length = m)
    (hp : ∀ u, F u ∈ sat.language ↔ bitParity u = true)
    {b : Bool} (hb : ∀ y : Word, y.length = QGCT.Relay.width m → y ∉ sat.language → f y = b)
    (j : ℕ) :
    mistakes (fun u => f (tag (F u) j)) b =
      (odds d).filter (fun u => f (tag (F u) j) = b) := by
  ext u
  simp only [mistakes,odds,mem_filter,mem_univ,true_and]
  by_cases h : bitParity u = true
  · rw [h]
    cases f (tag (F u) j) <;> cases b <;> decide
  have he := hb (tag (F u) j) (by rw [tag_length,hl]) (mt (tag_sat ..).mp (mt (hp u).mp h))
  rw [he,Bool.eq_false_iff.mpr h]
  cases b <;> decide


theorem forced_counts {F : BitString d → Word}
    (hl : ∀ u, (F u).length = m)
    (hp : ∀ u, F u ∈ sat.language ↔ bitParity u = true)
    (hF : Layout F) (h : Threshold f (QGCT.Relay.width m) k)
    (hd : k+2*r < d) (hm : 2 ≤ m) (hn : ¬ Mixed f m q) :
    (2*q+1)*(ball d r).card ≤ (odds d).card*q := by
  obtain ⟨b,hb,hy⟩ := (no_mixed_iff f hm q).mp hn
  let E := fun j u => f (tag (F u) j) = b
  have lo (j : ℕ) : (ball d r).card ≤ ((odds d).filter (E j)).card := by
    rw [← count_errors hl hp hb]
    exact mistake_bound (tagged_layout hF hl (by omega) j)
      (fun u => by rw [tag_length,hl]) h hd b
  have hi (u) (hu : u ∈ odds d) :
      ((range (2*q+1)).filter (fun j => E j u)).card ≤ q :=
    hy _ (hl _) ((hp _).mpr (mem_filter.mp hu).2)
  calc
    _ = ∑ _j ∈ range (2*q+1), (ball d r).card := by simp
    _ ≤ ∑ j ∈ range (2*q+1), ((odds d).filter (E j)).card :=
      sum_le_sum (fun j _ => lo j)
    _ = ∑ u ∈ odds d, ((range (2*q+1)).filter (fun j => E j u)).card := by
      simp only [card_filter]
      rw [sum_comm]
    _ ≤ ∑ _u ∈ odds d, q := sum_le_sum hi
    _ = _ := by simp

theorem mixed_panel {F : BitString d → Word}
    (hl : ∀ u, (F u).length = m)
    (hp : ∀ u, F u ∈ sat.language ↔ bitParity u = true)
    (hF : Layout F) (h : Threshold f (QGCT.Relay.width m) k)
    (hd : k+2*r < d) (hm : 2 ≤ m) (hq : 2^d ≤ 4*(ball d r).card) (q : ℕ) :
    Mixed f m q := by
  by_contra hn
  have hh := forced_counts hl hp hF h hd hm hn
  have he := odds_card (d := d) (by omega)
  have ho : (odds d).card ≤ 2*(ball d r).card := by omega
  have hu : 0 < (ball d r).card := by
    have : 0 < (2:ℕ)^d := by positivity
    omega
  nlinarith [Nat.mul_le_mul_right q ho]

end PolynomialPanel

end CloudGeometry

end QGCT.Cycles
