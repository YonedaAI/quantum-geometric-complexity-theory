module

public import QGCT.Consistency.PunctureRate
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Order.Extension.Linear

/-!
# A rank and sign obstruction for finite union matrices

On a set of d elements the matrix testing whether two subsets
cover the whole set has rank 2^d over every field. In a signed
positive semidefinite decomposition, both parts need rank at least
2^(d-1) for d positive. The proof uses one isotropic half and no
choice of eigenvectors.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Reflection

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix QGCT.Deletion

variable {d p q m n b k j : ℕ} {F G : Set Word} {x y z : Word}

open Cslib.Complexity.UniformDiagonalization Matrix

variable {α ι κ K : Type*} [Field K]


section Matrices

variable [Fintype κ]

theorem rank_add (A B : Matrix ι κ K) : (A+B).rank ≤ A.rank + B.rank := by
  rw [← finrank_range_mulVecLin,← finrank_range_mulVecLin,← finrank_range_mulVecLin,
    mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem rank_neg (A : Matrix ι κ K) : (-A).rank = A.rank := by
  have h : (-A).mulVecLin = -A.mulVecLin := by
    ext x i
    simp
  rw [← finrank_range_mulVecLin,← finrank_range_mulVecLin,h,LinearMap.range_neg]

theorem rank_diff (A B : Matrix ι κ K) : (A-B).rank ≤ A.rank + B.rank := by
  rw [sub_eq_add_neg]
  exact (rank_add A (-B)).trans_eq (by rw [rank_neg])

theorem triangular [Fintype ι] [PartialOrder ι] {A : Matrix ι ι K}
    (h : ∀ i j, A i j ≠ 0 → i ≤ j) (hd : ∀ i, A i i ≠ 0) :
    A.rank = Fintype.card ι := by
  let e : LinearExtension ι ≃ ι := Equiv.refl _
  let _ : Fintype (LinearExtension ι) := Fintype.ofEquiv ι e.symm
  let T := A.submatrix e e
  have ht : T.IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    by_contra hn
    exact hij.not_ge ((toLinearExtension (α := ι)).monotone (h _ _ hn))
  have he := Matrix.rank_of_det_ne_zero (ht.det_ne_zero_iff.mpr (fun i => hd (e i)))
  rwa [rank_submatrix,Fintype.card_congr e] at he

theorem full_injective [Fintype ι] {A : Matrix ι ι K} (h : A.rank = Fintype.card ι) :
    Function.Injective A.mulVec :=
  (LinearMap.injective_iff_surjective (f := A.mulVecLin)).mpr
    (mulVec_surjective_iff_rank_eq_card.mpr h)

/-- A null vector on any principal section of a positive form is null
against the other indices too, including repeated indices. -/
theorem null_section {P : Matrix ι ι ℝ} (hp : P.PosSemidef)
    {i : κ → ι} {x : κ → ℝ} (hx : (P.submatrix i i) *ᵥ x = 0) (j : κ → ι) :
    (P.submatrix j i) *ᵥ x = 0 := by
  let e : κ ⊕ κ → ι := Sum.elim i j
  let y : κ ⊕ κ → ℝ := Sum.elim x 0
  let M := P.submatrix e e
  have he (k) : (M *ᵥ y) k = ∑ u, P (e k) (i u) * x u := by
    simp [mulVec,dotProduct,Fintype.sum_sum_type,M,e,y]
  have h0 (u : κ) : (M *ᵥ y) (.inl u) = 0 := by
    rw [he]
    exact congrFun hx u
  have hh : star y ⬝ᵥ (M *ᵥ y) = 0 := by
    simp [dotProduct,Fintype.sum_sum_type,h0,y]
  have hv := (hp.submatrix e).dotProduct_mulVec_zero_iff.mp hh
  funext u
  exact (he (.inr u)).symm.trans (congrFun hv _)

theorem split_rank [Fintype ι] {P Q : Matrix ι ι ℝ} (hp : P.PosSemidef) (hq : Q.PosSemidef)
    {i j : κ → ι} (hz : ∀ a b, (P-Q) (i a) (i b) = 0)
    (hf : ((P-Q).submatrix j i).rank = Fintype.card κ) :
    Fintype.card κ ≤ P.rank ∧ Fintype.card κ ≤ Q.rank := by
  have he : P.submatrix i i = Q.submatrix i i := by
    ext a b
    exact sub_eq_zero.mp (hz a b)
  have hi : Function.Injective (P.submatrix i i).mulVec := by
    intro x y h
    have hx : P.submatrix i i *ᵥ (x-y) = 0 := by rw [mulVec_sub,h,sub_self]
    have hy := he ▸ hx
    apply sub_eq_zero.mp
    apply full_injective hf
    change (P.submatrix j i - Q.submatrix j i) *ᵥ (x-y) =
      (P.submatrix j i - Q.submatrix j i) *ᵥ 0
    rw [sub_mulVec,null_section hp hx j,null_section hq hy j,mulVec_zero,sub_self]
  have hr := Matrix.rank_of_isUnit _ (mulVec_injective_iff_isUnit.mp hi)
  refine ⟨hr.symm.trans_le (rank_submatrix_le_of_finite_width _ _ _),?_⟩
  rw [he] at hr
  exact hr.symm.trans_le (rank_submatrix_le_of_finite_width _ _ _)

end Matrices

section Families

variable [Fintype α] [DecidableEq α]

def cover (α : Type*) [Fintype α] [DecidableEq α] (c : K) :
    Matrix (Finset α) (Finset α) K :=
  Matrix.of fun s t => if s ∪ t = univ then c else 0

theorem complement (s t : Finset α) : sᶜ ∪ t = univ ↔ s ⊆ t := by
  constructor
  · intro h u hu
    have hv : u ∈ sᶜ ∪ t := by rw [h]; exact mem_univ _
    exact (mem_union.mp hv).resolve_left (notMem_compl.mpr hu)
  intro h
  ext u
  by_cases hu : u ∈ s
  · simp [h hu]
  simp [hu]

theorem cover_rank (α : Type*) [Fintype α] [DecidableEq α] {c : K} (hc : c ≠ 0) :
    (cover α c).rank = 2^Fintype.card α := by
  let e : Equiv.Perm (Finset α) := Function.Involutive.toPerm _ compl_compl
  rw [← rank_submatrix _ e (Equiv.refl _),← Fintype.card_finset]
  apply triangular
  · intro s t h
    change (if sᶜ ∪ t = univ then c else 0) ≠ 0 at h
    exact (complement _ _).mp (of_not_not (fun hn => h (ite_eq_right hn)))
  intro s
  change (if sᶜ ∪ s = univ then c else 0) ≠ 0
  rwa [ite_eq_left ((complement _ _).mpr (Subset.refl _))]

def skip (a : α) : Finset {x // x ≠ a} → Finset α :=
  Finset.map (Function.Embedding.subtype _)

omit [Fintype α] [DecidableEq α] in
theorem skipped (a : α) (s : Finset {x // x ≠ a}) : a ∉ skip a s := by
  intro ha
  obtain ⟨x,_,hx⟩ := mem_map.mp ha
  exact x.property hx

omit [Fintype α] [DecidableEq α] in
theorem skip_le (a : α) (s t : Finset {x // x ≠ a}) :
    skip a s ⊆ skip a t ↔ s ⊆ t := by
  exact Finset.map_subset_map

theorem cover_signs {P Q : Matrix (Finset α) (Finset α) ℝ}
    (hp : P.PosSemidef) (hq : Q.PosSemidef) {c : ℝ} (hc : c ≠ 0)
    (he : P - Q = cover α c) (a : α) :
    2^(Fintype.card α - 1) ≤ P.rank ∧ 2^(Fintype.card α - 1) ≤ Q.rank := by
  let i := skip a
  let j := fun s => (i s)ᶜ
  have hz (s t) : (P-Q) (i s) (i t) = 0 := by
    rw [he]
    apply ite_eq_right
    intro h
    exact (show a ∉ i s ∪ i t by simp [i,skipped]) (by rw [h]; exact mem_univ _)
  have hf : ((P-Q).submatrix j i).rank = Fintype.card (Finset {x // x ≠ a}) := by
    rw [he]
    apply triangular
    · intro s t hh
      change (if (skip a s)ᶜ ∪ skip a t = univ then c else 0) ≠ 0 at hh
      exact (skip_le a _ _).mp ((complement _ _).mp (of_not_not (fun hn => hh (ite_eq_right hn))))
    intro s
    change (if (skip a s)ᶜ ∪ skip a s = univ then c else 0) ≠ 0
    rwa [ite_eq_left ((complement _ _).mpr (Subset.refl _))]
  have h := split_rank hp hq hz hf
  rw [Fintype.card_finset,Fintype.card_subtype_compl (fun x => x = a),
    Fintype.card_subtype_eq] at h
  exact h

end Families


/-- A rejecting mask contains no accepted point. -/
def avoids (w : α → Prop) (s : Finset α) := ∀ a ∈ s, ¬w a

def bit (K : Type*) [Field K] (p : Prop) : K := if p then 1 else 0

def moment (K : Type*) [Field K] [DecidableEq α] (g : Finset α → Prop) :
    Matrix (Finset α) (Finset α) K := Matrix.of fun s t => bit K (g (s ∪ t))

def sectionMap (u : Finset α) : Finset ↥u → Finset α :=
  Finset.map (Function.Embedding.subtype _)

structure Initial (g : Finset α → Prop) (w : α → Prop) (u : Finset α) : Prop where
  fails : ¬(g u ↔ avoids w u)
  exact_on : ∀ v, v ⊆ u → v ≠ u → (g v ↔ avoids w v)

variable {g : Finset α → Prop} {w : α → Prop} {u : Finset α}

theorem first (h : ¬(g u ↔ avoids w u)) : ∃ v, v ⊆ u ∧ Initial g w v := by
  have hex : ∃ m, ∃ v, v ⊆ u ∧ ¬(g v ↔ avoids w v) ∧ v.card = m :=
    ⟨_,u,Subset.refl _,h,rfl⟩
  obtain ⟨v,hv,hh,he⟩ := Nat.find_spec hex
  refine ⟨v,hv,hh,?_⟩
  intro s hs hn
  by_contra hb
  have hlt := card_lt_card (show s ⊂ v from ⟨hs,fun ht => hn (Subset.antisymm hs ht)⟩)
  exact hlt.not_ge (he.trans_le (Nat.find_min' hex ⟨s,hs.trans hv,hb,rfl⟩))

theorem bit_iff (K : Type*) [Field K] {p q : Prop} : bit K p = bit K q ↔ (p ↔ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [bit,hp,hq]

theorem avoids_union [DecidableEq α] (w : α → Prop) (s t : Finset α) :
    avoids w (s ∪ t) ↔ avoids w s ∧ avoids w t := by
  simp only [avoids,mem_union]
  constructor
  · exact fun h => ⟨fun a ha => h a (.inl ha),fun a ha => h a (.inr ha)⟩
  exact fun h a ha => ha.elim (h.1 a) (h.2 a)

theorem genuine (K : Type*) [Field K] [DecidableEq α] (w : α → Prop) :
    moment K (avoids w) =
      vecMulVec (fun s => bit K (avoids w s)) (fun s => bit K (avoids w s)) := by
  ext s t
  simp only [moment,of_apply,vecMulVec_apply,bit,avoids_union]
  split_ifs <;> simp_all

theorem section_subset (u : Finset α) (s : Finset ↥u) : sectionMap u s ⊆ u := by
  intro x hx
  obtain ⟨v,_,rfl⟩ := mem_map.mp hx
  exact v.property

theorem whole (u : Finset α) : sectionMap u univ = u :=
  eq_of_subset_of_card_le (section_subset _ _) (by rw [sectionMap,card_map,card_univ,Fintype.card_coe])

theorem section_eq (u : Finset α) (s : Finset ↥u) :
    sectionMap u s = u ↔ s = univ := by
  constructor
  · intro h
    exact Finset.map_inj.mp (h.trans (whole _).symm)
  rintro rfl
  exact whole _

theorem Initial.section_diff [DecidableEq α] (h : Initial g w u) (K : Type*) [Field K] :
    (moment K g - moment K (avoids w)).submatrix (sectionMap u) (sectionMap u) =
      cover ↥u (bit K (g u) - bit K (avoids w u)) := by
  ext s t
  have hs : sectionMap u s ∪ sectionMap u t = sectionMap u (s ∪ t) := (map_union _ _).symm
  change bit K (g (sectionMap u s ∪ sectionMap u t)) - bit K (avoids w (sectionMap u s ∪ sectionMap u t)) =
    (if s ∪ t = univ then bit K (g u) - bit K (avoids w u) else 0)
  rw [hs]
  by_cases ht : s ∪ t = univ
  · rw [ite_eq_left ht,ht,whole]
  have hh := h.exact_on _ (section_subset _ _) (mt (section_eq u _).mp ht)
  rw [ite_eq_right ht,(bit_iff K).mpr hh,sub_self]

theorem genuine_psd [DecidableEq α] (w : α → Prop) : (moment ℝ (avoids w)).PosSemidef := by
  rw [genuine]
  exact posSemidef_vecMulVec_self_star _

theorem genuine_small (K : Type*) [Field K] [Fintype α] [DecidableEq α] (w : α → Prop) :
    (moment K (avoids w)).rank ≤ 1 := by
  rw [genuine]
  exact rank_vecMulVec_le _ _

theorem Initial.rank [Fintype α] [DecidableEq α] (h : Initial g w u) (K : Type*) [Field K] :
    2^u.card ≤ (moment K g).rank + 1 := by
  have hd : bit K (g u) - bit K (avoids w u) ≠ 0 :=
    sub_ne_zero.mpr (mt (bit_iff _).mp h.fails)
  have hr := rank_submatrix_le_of_finite_width (moment K g - moment K (avoids w))
    (sectionMap u) (sectionMap u)
  rw [h.section_diff,cover_rank ↥u hd,Fintype.card_coe] at hr
  exact hr.trans ((rank_diff _ _).trans (Nat.add_le_add_left (genuine_small K w) _))

theorem Initial.signs [Fintype α] [DecidableEq α] (h : Initial g w u) (hu : u.Nonempty)
    {P Q : Matrix (Finset α) (Finset α) ℝ} (hp : P.PosSemidef) (hq : Q.PosSemidef)
    (he : moment ℝ g = P-Q) :
    2^(u.card-1) ≤ P.rank ∧ 2^(u.card-1) ≤ Q.rank+1 := by
  have hd : bit ℝ (g u) - bit ℝ (avoids w u) ≠ 0 :=
    sub_ne_zero.mpr (mt (bit_iff _).mp h.fails)
  have hy := h.section_diff ℝ
  rw [he,sub_sub] at hy
  obtain ⟨a,ha⟩ := hu
  have hh := cover_signs (hp.submatrix (sectionMap u))
    ((hq.add (genuine_psd w)).submatrix (sectionMap u)) hd hy ⟨a,ha⟩
  rw [Fintype.card_coe] at hh
  refine ⟨hh.1.trans (rank_submatrix_le_of_finite_width _ _ _),?_⟩
  exact hh.2.trans ((rank_submatrix_le_of_finite_width _ _ _).trans
    ((rank_add _ _).trans (Nat.add_le_add_left (genuine_small ℝ w) _)))

/-- The additive rank of a positive-semidefinite correction, equivalent to
the number of negative eigenvalues. Only the factorization is used here. -/
def Correction [Fintype ι] (A : Matrix ι ι ℝ) (b : ℕ) :=
  ∃ Q : Matrix ι ι ℝ, Q.PosSemidef ∧ Q.rank ≤ b ∧ (A+Q).PosSemidef

theorem Initial.correction [Fintype α] [DecidableEq α] (h : Initial g w u) (hu : u.Nonempty)
    (hc : Correction (moment ℝ g) b) : 2^(u.card-1) ≤ b+1 := by
  obtain ⟨Q,hq,hr,hp⟩ := hc
  exact (h.signs hu hp hq (add_sub_cancel_right _ _).symm).2.trans (Nat.add_le_add_right hr _)

end QGCT.Consistency.Reflection
