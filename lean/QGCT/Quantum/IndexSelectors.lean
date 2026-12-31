module

public import QGCT.Quantum.IndexMatching

/-!
# Two independent matching edges per selected coordinate

Give every data vertex a separate auxiliary vertex. Construct disjoint
segments at both kinds of vertices, with two designated matching edges
available for queries. The remaining space can be traversed arbitrarily.
-/

@[expose] public section

noncomputable section

open Finset Equiv Equiv.Perm Cslib QGCT.BooleanSemantics

namespace QGCT.Quantum.Access

variable {m : ℕ} {X : Finset (Fin m)} {L : Finset (Fin (m*m))}

structure Selectors (X : Finset (Fin m)) (L : Finset (Fin (m*m))) where
  Y : Finset (Fin m)
  sub : X ⊆ Y
  aux : ↥X ↪ ↥Y
  outside : ∀ i, (aux i).val ∉ X
  R : Routes Y univ
  arc : ∀ j, edge (R.left j) (R.right j) ∈ L

theorem selectors_exist (hl : L ⊆ arcInputs m) (ht : 20*X.card*m < L.card) :
    Nonempty (Selectors X L) := by
  have hu : L.card ≤ m*m := (card_le_univ _).trans_eq (Fintype.card_fin _)
  have hx : 20*X.card < m := lt_of_mul_lt_mul_right (ht.trans_le hu) (Nat.zero_le _)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥X ≤ Fintype.card ↥(Xᶜ) by
      rw [Fintype.card_coe,Fintype.card_coe,card_compl,Fintype.card_fin]; omega)
  let w : ↥X → Fin m := fun i => (f i).val
  let Y := X ∪ univ.image w
  have hy : Y.card ≤ 2*X.card :=
    (card_union_le _ _).trans (by
      rw [two_mul]
      exact Nat.add_le_add_left (card_image_le.trans_eq (by simp)) _)
  have hb : 2*(Y.card+2*Fintype.card (Bool × ↥Y)) ≤ 20*X.card := by
    simp; omega
  obtain ⟨a,b,ha,hb',hab,he⟩ := matching hl ((Nat.mul_le_mul_right m hb).trans_lt ht)
  let aux : ↥X ↪ ↥Y :=
    ⟨fun i => ⟨w i,mem_union_right _ (mem_image_of_mem _ (mem_univ i))⟩,
      fun _ _ h => f.injective (Subtype.ext (congrArg (Subtype.val : ↥Y → Fin m) h))⟩
  exact ⟨⟨Y,subset_union_left,aux,fun i => mem_compl.mp (f i).property,
    ⟨a,b,ha,hb',hab,fun _ _ => mem_univ _⟩,he⟩⟩

namespace Selectors

variable (A : Selectors X L)

def site (i : ↥X) : ↥A.Y := ⟨i.val,A.sub i.property⟩
def r (i : ↥X) := A.R.r (A.site i)
def s (i : ↥X) := A.R.s (A.site i)
def b (i : ↥X) := A.R.b (A.site i)
def c (i : ↥X) := A.R.c (A.site i)
def u (i : ↥X) := A.R.r (A.aux i)
def w (i : ↥X) := (A.aux i).val
def v (i : ↥X) := A.R.s (A.aux i)

lemma site_inj : Function.Injective A.site := fun _ _ h => Subtype.ext (congrArg (Subtype.val : ↥A.Y → Fin m) h)
lemma r_inj : Function.Injective A.r := A.R.r_inj.comp A.site_inj
lemma b_inj : Function.Injective A.b := A.R.b_inj.comp A.site_inj
lemma u_inj : Function.Injective A.u := A.R.r_inj.comp A.aux.injective
lemma w_inj : Function.Injective A.w := Subtype.val_injective.comp A.aux.injective

lemma rx (i) : A.r i ∉ X := fun h => A.R.freshL _ (A.sub h)
lemma bx (i) : A.b i ∉ X := fun h => A.R.freshL _ (A.sub h)
lemma ux (i) : A.u i ∉ X := fun h => A.R.freshL _ (A.sub h)
lemma wx (i) : A.w i ∉ X := A.outside i
lemma rb (i j) : A.r i ≠ A.b j := A.R.rb _ _
lemma ub (i j) : A.u i ≠ A.b j := A.R.rb _ _
lemma ru (i j) : A.r i ≠ A.u j := fun h =>
  A.outside j (show A.w j ∈ X from (show i.val = A.w j from congrArg (Subtype.val : ↥A.Y → Fin m) (A.R.r_inj h)) ▸ i.property)
lemma wr (i j) : A.w i ≠ A.r j := A.R.xl _ _
lemma wb (i j) : A.w i ≠ A.b j := A.R.xl _ _
lemma wu (i j) : A.w i ≠ A.u j := A.R.xl _ _
lemma wc (i j) : A.w i ≠ A.c j := A.R.xr _ _
lemma xs (i j : ↥X) : i.val ≠ A.s j := A.R.xr (A.site i) _
lemma xr (i j : ↥X) : i.val ≠ A.r j := A.R.xl (A.site i) _
lemma xu (i j : ↥X) : i.val ≠ A.u j := A.R.xl (A.site i) _
lemma xb (i j : ↥X) : i.val ≠ A.b j := A.R.xl (A.site i) _
lemma xw (i j : ↥X) : i.val ≠ A.w j := fun h => A.wx j (h ▸ i.property)

lemma path {σ : Perm (Fin m)} (h : A.R.Segments σ) (i : ↥X) :
    σ (A.r i) = i.val ∧ σ i.val = A.s i ∧ σ (A.s i) = A.b i ∧ σ (A.b i) = A.c i :=
  h (A.site i)

lemma path_aux {σ : Perm (Fin m)} (h : A.R.Segments σ) (i : ↥X) :
    σ (A.u i) = A.w i ∧ σ (A.w i) = A.v i := ⟨(h (A.aux i)).1,(h (A.aux i)).2.1⟩

end Selectors

/-- Move a single vertex after another vertex, keeping the cycle spanning. -/
theorem move_one {σ : Perm (Fin m)} {p u w : Fin m} (hσ : σ.IsCycleOn Set.univ)
    (h : σ u = w) (hpu : p ≠ u) (hpw : p ≠ w) (huw : u ≠ w) :
    ∃ τ : Perm (Fin m), τ.IsCycleOn Set.univ ∧ τ p = w ∧ τ u = σ w ∧ τ w = σ p ∧
      ∀ x, x ≠ p → x ≠ u → x ≠ w → τ x = σ x := by
  have h₁ := contract_mem_cyclesOn (mem_cyclesOn_univ.mpr hσ) (mem_univ u) h
  have h₂ := extend_mem_cyclesOn h₁ (mem_erase.mpr ⟨hpw,mem_univ _⟩) (mem_univ _)
  refine ⟨_,mem_cyclesOn_univ.mp h₂,?_,?_,?_,?_⟩
  · rw [Perm.mul_apply,swap_apply_left,Perm.mul_apply,swap_apply_right,h]
  · rw [Perm.mul_apply,swap_apply_of_ne_of_ne hpu.symm huw,Perm.mul_apply,swap_apply_left]
  · rw [Perm.mul_apply,swap_apply_right,Perm.mul_apply,swap_apply_of_ne_of_ne hpu hpw]
  · intro x hx hu hw
    rw [Perm.mul_apply,swap_apply_of_ne_of_ne hx hw,Perm.mul_apply,swap_apply_of_ne_of_ne hu hw]

end QGCT.Quantum.Access
