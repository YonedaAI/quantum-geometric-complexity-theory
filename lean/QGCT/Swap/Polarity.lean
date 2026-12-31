module

public import QGCT.Swap.Assisted
public import QGCT.Cycles.SatCloudConcentration

/-!
# A single color certifies the full Hamming ball query obstruction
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
variable {M t : ℕ}

theorem flat (n k : ℕ) : Threshold (fun _ => false) n k :=
  ⟨0,fun _ _ => 0,fun i => Fin.elim0 i,by simp⟩

theorem half (hd : 2*r < d) : 2*(ball d r).card ≤ 2^d := by
  have he : errors (fun _ => false) d = odds d := by
    ext v
    simp [errors,mistakes,response,odds]
  have hl := error_bound (f:=fun _ => false) (d:=d) (r:=r) (flat _ 0) (by omega)
  rw [he] at hl
  have ho := odds_card (d:=d) (by omega)
  omega

theorem dichotomy (hd : 0 < d) (f : Word → Bool) :
    (∃ c : Bool, (∀ y : Word, y.length = length d → y ∉ sat.language → f y = c) ∧
      ∀ v ∈ errors f d, Pair f v .lower c) ∨
    ∃ z, 2*z = 2^d ∧ Nonempty (Relay.Cloud f (length d) z) := by
  let c := f (word (d:=d) (fun _ => false) 1)
  have hc : NegativeColor f (length d) c :=
    ⟨_,word_length hd _ (.inl rfl),low _,rfl⟩
  by_cases hm : ∀ y : Word, y.length = length d → y ∉ sat.language → f y = c
  · left
    refine ⟨c,hm,fun v hv => ?_⟩
    have he := error_at hv
    have h₁ : f (word v 1) = c := hm _ (word_length hd v (.inl rfl)) (low _)
    have hb : bitParity v = true := by
      by_contra hn
      exact hn (he.mp ((hm _ (word_length hd v (.inr (.inl rfl)))
        (mt (middle hd v).mp hn)).trans h₁.symm))
    exact ⟨(middle hd v).mpr hb,low _,(he.mpr hb).trans h₁,h₁⟩
  right
  push Not at hm
  obtain ⟨y,hy,hno,hf⟩ := hm
  have hh (b : Bool) : NegativeColor f (length d) b := by
    by_cases h : b = c
    · exact h.symm ▸ hc
    exact ⟨y,hy,hno,(Bool.eq_not_of_ne hf).trans (Bool.eq_not_of_ne h).symm⟩
  have hs : Separated (fun u : BitString d => word u 4) (length d) :=
    ⟨fun u => word_length hd u (.inr (.inr rfl)), high hd, fun _ _ _ h h' => orthogonal h h'⟩
  cases d with
  | zero => omega
  | succ d =>
    exact ⟨2^d,by rw [pow_succ,Nat.mul_comm],hs.mono_cloud (fun _ => hh _)⟩

theorem capture (hd : 0 < d) (f : Word → Bool) (hm : 2*M ≤ 2^d)
    (he : M ≤ (errors f d).card) :
    ∃ z ≥ M, Nonempty (Relay.Cloud f (length d) z) := by
  rcases dichotomy hd f with ⟨c,hc,hp⟩|⟨z,hz,hs⟩
  · have hsub : errors f d ⊆ positiveClass (fun v => f (word v 2)) c := by
      intro v hv
      have hh := hp v hv
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(middle hd v).mp hh.1⟩,hh.2.2.1⟩
    let v : BitString d := fun _ => false
    have ht := word_length hd v (.inl rfl)
    exact ⟨_,he.trans (card_le_card hsub),PolynomialPanel.class_cloud
      (F:=fun v => word v 2) (fun v => word_length hd v (.inr (.inl rfl)))
      (middle hd) (fun _ _ _ h h' => orthogonal h h') ⟨_,ht,low v,hc _ ht (low v)⟩⟩
  exact ⟨z,by omega,hs⟩

theorem full_ball (hk : Threshold (response f) (length d) k) (hd : k+2*r < d)
    (h : resources f (length d) t) : (ball d r).card ≤ 36*t^2 := by
  obtain ⟨z,hz,⟨C⟩⟩ := capture (by omega) f (half (by omega)) (error_bound hk hd)
  obtain ⟨Z,inst,D,ht,hs⟩ := h (f C.base)
  exact hz.trans ((C.energy D hs).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 2)))
end QGCT.Swap
