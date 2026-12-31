module

public import QGCT.Swap.Transfer
public import QGCT.Cycles.SatCloudRobust

/-!
# A fixed Boolean difference must have high polynomial threshold degree
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Swap

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Deletion QGCT.Consistency
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity
open QGCT.Cycles.CloudGeometry
open QGCT.Consistency.Width (Regular Aligned Step Adjacent Breach Calibrated)
open QGCT.Triples (Window At)
variable {d n k r : ℕ} {f : Word → Bool} {F : Set Word} {x y z : Word}
local notation "liftName" => QGCT.Triples.address

open PolynomialPanel

def Free (f : Word → Bool) (n : ℕ) :=
  ∀ x y, List.length x = n → Triples.Window x y → ¬ Triples.Match f x y

theorem proper (h : ∀ x, x ∈ sat.language ↔ f x = true) (n : ℕ) : Free f n :=
  fun x y _ _ ⟨hx,hy,he⟩ => hy ((h y).mpr (he ▸ (h x).mp hx))

theorem Pair.window {b : Bool} {v : BitString d} {a : Move} (_ : Pair f v a b) :
    Window (word v (pos a)) (word v (neg a)) := by
  rcases sites (d:=d) a with h|h|h
  · exact .inl (h v)
  · exact .inr (.inl (h v))
  exact .inr (.inr (h v))

theorem forced (hd : 0 < d) (hf : Free f (length d)) (v : BitString d) :
    response f (word v 1) = bitParity v := by
  by_contra h
  have hm : v ∈ errors f d := mem_filter.mpr ⟨mem_univ _,by simpa using h⟩
  obtain ⟨m,hp⟩ := pair hd hm
  exact hf _ _ (word_length hd v (lanes m.1).1) hp.window
    ⟨hp.1,hp.2.1,hp.2.2.1.trans hp.2.2.2.symm⟩

theorem necessary (hf : Free f (length d)) (hk : Threshold (response f) (length d) k) :
    d ≤ k := by
  by_contra! h
  have hh := error_bound (r:=0) hk (by omega)
  have ha : (∅ : Finset (Fin d)) ∈ ball d 0 := by simp [ball]
  obtain ⟨v,hv⟩ := card_pos.mp ((card_pos.mpr ⟨_,ha⟩).trans_le hh)
  have hx := (mem_filter.mp hv).2
  exact hx (by simpa using forced (by omega) hf v)

theorem sat_order (hf : ∀ x, x ∈ sat.language ↔ f x = true)
    (hk : Threshold (response f) (length d) k) : d ≤ k :=
  necessary (proper hf _) hk
end QGCT.Swap
