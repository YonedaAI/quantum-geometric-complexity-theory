module

public import QGCT.Masking.QueryRidgeBarrier
public import QGCT.Masking.NoisePadding

/-!
# A small family of offset sets with private points

A subset of a padded cubic graph gives arbitrarily prescribed
polynomially many offsets with pairwise translate intersections
at most two. Any collection of at most d distinct translated blocks
and singletons then has an entry occurring in just one block.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Noise
open scoped Classical

namespace Coherent.Tagged

variable {n m p d : ℕ} {A : Finset (BitString n)} {D : ℕ → ℕ}

def SparseOffsets (A : Finset (BitString n)) :=
  ∀ x y : BitString n, x ≠ y → #(A.image (shift x) ∩ A.image (shift y)) ≤ 2

theorem subset_thin {f : BooleanFunction n} (h : Thin f) (ha : ∀ x ∈ A, f x = true) :
    SparseOffsets A := by
  intro x y hxy
  have he : A.image (shift x) ∩ A.image (shift y) ⊆ common f x y := by
    intro a hw
    obtain ⟨hu,hv⟩ := mem_inter.mp hw
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_,?_⟩
    · obtain ⟨r,hr,rfl⟩ := mem_image.mp hu
      rw [hits,shift_comm _ x,shift_twice,ha r hr]
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hv
    rw [hits,shift_comm _ y,shift_twice,ha r hr]
  apply (card_le_card he).trans
  rw [common_count]
  apply h
  intro hh
  apply hxy.symm
  rw [← shift_twice x y,hh,shift_comm,shift_origin]

theorem make_aux (hm : 0 < m) (p : ℕ) (hd : d ≤ 2^m) :
    ∃ A : Finset (BitString (m+m+p)), #A = d ∧ SparseOffsets A := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let b := wordBasis m
  let f := fixed p (graph b)
  let a := fun x : BitString m => Fin.append (Fin.append x (cube b x)) (origin p)
  have hi : Function.Injective a := by
    intro x y he
    simpa [a] using congrArg (fun t => front m m (front (m+m) p t)) he
  have hu (x) : f (a x) = true := by simp [f,a,graph]
  have hh : d ≤ #(univ.image a) := hd.trans_eq (by rw [card_image_of_injective _ hi,card_univ,rows])
  obtain ⟨A,hA,he⟩ := exists_subset_card_eq hh
  refine ⟨A,he,subset_thin ((graph_thin b).fixed p) ?_⟩
  intro x hx
  obtain ⟨y,_,rfl⟩ := mem_image.mp (hA hx)
  exact hu y

theorem make (hn : 2 ≤ n) (hd : d ≤ 2^(n/2)) :
    ∃ A : Finset (BitString n), #A = d ∧ SparseOffsets A := by
  have hh := make_aux (by omega : 0 < n/2) (n-(n/2+n/2)) hd
  rwa [show n/2+n/2+(n-(n/2+n/2)) = n by omega] at hh

theorem offsets (hd : PolynomiallyBounded D) :
    ∀ᶠ n in atTop, ∃ A : Finset (BitString n), #A = 2*D n+1 ∧ SparseOffsets A := by
  have hp : PolynomiallyBounded (fun n => 2*(2*D n+1)^2) := by fun_prop
  filter_upwards [growth_geometric hp (by norm_num : (1:ℝ)<2),eventually_ge_atTop 2] with n hn ht
  apply make ht
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (Nat.zero_le _)
  have hu : 2*(2*D n+1)^2 ≤ 2^n := by exact_mod_cast hn
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  rw [← pow_mul,← pow_succ']
  exact hu.trans (Nat.pow_le_pow_right (by decide) (by omega))

def blocks (A : Finset (BitString n)) (s : Bool) (x : BitString (n+1)) :=
  if x 0 ^^ s then {rest x} else A.image (shift (rest x))

theorem offset_size (A : Finset (BitString n)) {d : ℕ} (ha : #A = 2*d+1) (s)
    (x : BitString (n+1)) : #(blocks A s x) ≤ 2*d+1 := by
  unfold blocks
  split
  · simp
  exact card_image_le.trans_eq ha

theorem hits_one (A : Finset (BitString n)) (h : SparseOffsets A)
    (s : Bool) (x y : BitString (n+1)) (hu : x ≠ y) :
    #(blocks A s x ∩ blocks A s y) ≤ 2 := by
  unfold blocks
  split_ifs with hx hy
  · exact (card_le_card inter_subset_left).trans (by simp)
  · exact (card_le_card inter_subset_left).trans (by simp)
  · exact (card_le_card inter_subset_right).trans (by simp)
  apply h
  intro he
  apply hu
  have hh : x 0 = y 0 := by
    cases s <;> cases h₁ : x 0 <;> cases h₂ : y 0 <;> simp_all
  rw [← push_rest x,he,hh,push_rest]

theorem private_point (ha : #A = 2*d+1) (h : SparseOffsets A)
    {S : Finset (BitString (n+1))} (hs : S.Nonempty) (hd : #S ≤ d) (s : Bool) :
    ∃ x ∈ S, ∃ z ∈ blocks A s x, ∀ y ∈ S, y ≠ x → z ∉ blocks A s y := by
  by_cases hh : ∃ x ∈ S, ¬(x 0 ^^ s) = true
  · obtain ⟨x,hx,hb⟩ := hh
    let L := blocks A s x
    let W := (S.erase x).biUnion (fun y => L ∩ blocks A s y)
    have he : #L = 2*d+1 := by
      unfold L
      rw [blocks,ite_eq_right hb,card_image_of_injective]
      · exact ha
      exact (Rigidity.translate (rest x)).injective
    have hw : #W ≤ d * 2 := by
      apply card_biUnion_le.trans
      apply (sum_le_sum (fun y hy => hits_one A h s x y (Ne.symm (mem_erase.mp hy).1))).trans
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ ((card_erase_le ..).trans hd)
    obtain ⟨z,hz,hn⟩ := exists_mem_notMem_of_card_lt_card (show #W < #L by omega)
    exact ⟨x,hx,z,hz,fun y hy hyx hu => hn (mem_biUnion.mpr
      ⟨y,mem_erase.mpr ⟨hyx,hy⟩,mem_inter.mpr ⟨hz,hu⟩⟩)⟩
  push Not at hh
  obtain ⟨x,hx⟩ := hs
  refine ⟨x,hx,rest x,by simp [blocks,hh x hx],?_⟩
  intro y hy hyx hz
  have he : rest x = rest y := by simpa [blocks,hh y hy] using hz
  have hb : x 0 = y 0 := by
    have h₁ := hh x hx
    have h₂ := hh y hy
    cases s <;> cases h₃ : x 0 <;> cases h₄ : y 0 <;> simp_all
  apply hyx.symm
  rw [← push_rest x,he,hb,push_rest]

end Coherent.Tagged

end QGCT.Masking
