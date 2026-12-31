module

public import QGCT.Spans.Sparse

/-!
# One selected projection gives a new chargeable direction
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Spans

open Locality Cuts

variable {n m k d : ℕ} {R : Finset (BitString n)}
variable {I : Type*} [Fintype I] {C D : Code n} {g f : BooleanFunction n}

abbrev Trial (n : ℕ) := Fin n → Bool

def candidate (x : Trial n) := bundle (randomSet x)

def selected (C : Code n) (R : Finset (BitString n)) (x : Trial n) :=
  outside C R ∩ randomSet x

theorem one_valid {x : Trial n} {i : Fin n} (h : selected C R x = {i}) :
    Valid C R (candidate x) := by
  have hh : C.Fits R (plus (candidate x) (bundle (selected C R x))) :=
    discard C R (randomSet x)
  rw [h,bundle_single] at hh
  obtain ⟨a,ha,he⟩ := hh
  refine ⟨a,ha,lit i,in_base C (show lit i ∈ inputs n from ⟨i,rfl⟩),?_⟩
  intro y hy
  simp [plus,he y hy]

theorem one_new {x : Trial n} {i : Fin n} (h : selected C R x = {i}) :
    ¬ C.Fits R (candidate x) := by
  have hi : i ∈ selected C R x := by rw [h]; simp
  have hn := (outside_mem _).mp (mem_inter.mp hi).1
  have hh : C.Fits R (plus (candidate x) (bundle (selected C R x))) :=
    discard C R (randomSet x)
  rw [h,bundle_single,plus_comm] at hh
  intro hc
  have ht := fits_plus hh hc
  rw [cancel] at ht
  exact hn ht

theorem valid_mono (h : C.words ⊆ D.words) (hv : Valid C R g) : Valid D R g := by
  obtain ⟨a,ha,f,hf,he⟩ := hv
  exact ⟨a,h ha,f,base_mono h hf,he⟩

theorem combine {x y : Trial n} (r : Row n) (hk : Room k r (extend C (candidate y))) {i : Fin n}
    (hx : selected C r.points x = {i}) (hy : i ∉ selected C r.points y) :
    gain r C (bundle (insert i (selected C r.points y))) ≤
      gain r C (candidate y) + invoice k r (extend C (candidate y)) (candidate x) := by
  have h₁ : C.Fits r.points (plus (candidate x) (bundle (selected C r.points x))) :=
    discard _ _ _
  have h₂ : C.Fits r.points (plus (candidate y) (bundle (selected C r.points y))) :=
    discard _ _ _
  rw [hx,bundle_single] at h₁
  have he := fits_plus h₁ h₂
  have swap (a b c d : BooleanFunction n) :
      plus (plus a b) (plus c d) = plus (plus b d) (plus c a) := by
    rw [plus_comm a b,plus_assoc,plus_comm c d,← plus_assoc a,plus_comm a d,
      plus_assoc d,← plus_assoc,plus_comm a c]
  rw [swap] at he
  rw [bundle_insert hy,shift_eq r he]
  exact (gain_chain r _ _ _).trans (add_le_add le_rfl
    (invoice_covers r hk (valid_mono (retain _ _) (one_valid hx))))

end QGCT.Spans
