module

public import QGCT.Cycles.SatCloudLayoutRank
public import Mathlib.Data.Nat.Dist

/-!
# Distances from a fixed coordinate to distinct integer positions

Layer counting gives a lower bound t(A−t) for any t≤A/2, sharp at
an interval centered on the chosen coordinate. A parallel counting
bound applies to any Boolean partition of the ambient positions.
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


namespace Suffix
open QGCT.Deletion (formula parse clause lit semantics)
variable {I : Type} {b m t : ℕ}

namespace Cut
open QGCT.Catalog.Split (Name number number_inj number_length reject accept)
variable {x y P : Word} {a s j L M : ℕ} {c : Bool}

namespace Layout
open Line
variable {K : Type*} [Field K] {φ : Bool → K} {η : Rate}

variable {σ : Equiv.Perm (Fin n)}

variable {A : ℕ}

theorem near (u : Fin A → ℕ) (hu : Function.Injective u) (p j : ℕ) :
    (univ.filter (fun i => Nat.dist (u i) p ≤ j)).card ≤ 2*j+1 := by
  let T := Ico (p-j) (p+j+1)
  have he : (univ.filter (fun i => Nat.dist (u i) p ≤ j)).card ≤ T.card := by
    refine card_le_card_of_injOn u ?_ hu.injOn
    intro i hi
    have h := (mem_filter.mp hi).2
    unfold Nat.dist at h
    rw [Finset.mem_coe,mem_Ico]
    omega
  exact he.trans (by unfold T;rw [Nat.card_Ico];omega)

theorem far (u : Fin A → ℕ) (hu : Function.Injective u) (p j : ℕ) :
    A-(2*j+1) ≤ ∑ i, (if j < Nat.dist (u i) p then 1 else 0 : ℕ) := by
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  have h := near u hu p j
  have he := card_filter_add_card_filter_not (s := (univ : Finset (Fin A)))
    (fun i => Nat.dist (u i) p ≤ j)
  simp only [not_le,card_univ,Fintype.card_fin] at he
  omega

theorem clipped_distance (u : Fin A → ℕ) (hu : Function.Injective u) (p : ℕ)
    (hj : 2*j ≤ A) :
    j*(A-j) ≤ ∑ i, min (Nat.dist (u i) p) j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hh (i : Fin A) : min (Nat.dist (u i) p) (j+1) =
        min (Nat.dist (u i) p) j + (if j < Nat.dist (u i) p then 1 else 0 : ℕ) := by
      split <;> omega
    simp only [hh,sum_add_distrib]
    refine le_trans ?_ (Nat.add_le_add (ih (by omega)) (far u hu p j))
    rw [show A-j = A-(j+1)+1 by omega,add_mul,mul_add]
    omega

theorem spread (u : Fin A → ℕ) (hu : Function.Injective u) (p : ℕ) (hj : 2*j ≤ A) :
    j*(A-j) ≤ ∑ i, Nat.dist (u i) p :=
  (clipped_distance u hu p hj).trans (sum_le_sum fun _ _ => min_le_left _ _)


theorem unlike (u : Fin A → ℕ) (hu : Function.Injective u) (hn : ∀ i, u i < n)
    (k p : ℕ) :
    A-(n-depth n k) ≤ ∑ i, (if decide (u i < k) ≠ decide (p < k) then 1 else 0 : ℕ) := by
  let F (i : Fin A) := decide (u i < k) = decide (p < k)
  let T := if p < k then range (min k n) else Ico k n
  have hT : T.card ≤ n-depth n k := by
    unfold T depth
    split
    · rw [card_range];omega
    rw [Nat.card_Ico];omega
  have h : (univ.filter F).card ≤ T.card := by
    refine card_le_card_of_injOn u ?_ hu.injOn
    intro i hi
    have hs := (mem_filter.mp hi).2
    have hi' := hn i
    rw [Finset.mem_coe]
    unfold T
    unfold F at hs
    split
    · rw [mem_range]
      simp_all
    rw [mem_Ico]
    simp_all
  have he := card_filter_add_card_filter_not (s := (univ : Finset (Fin A))) F
  rw [card_univ,Fintype.card_fin] at he
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  change _ ≤ (univ.filter fun i => ¬ F i).card
  omega

structure Slide (f : Word → Bool) (n d A : ℕ) (c : Bool) where
  sample : Fin A → Comparison f n d c
  inject : ∀ i, Function.Injective fun j => (sample j).left i
  right : Fin d → ℕ
  fixed : ∀ j i, (sample j).right i = right i

namespace Slide
variable (S : Slide f n d A c) (σ : Equiv.Perm (Fin n))

theorem stretch (hj : 2*j ≤ A) :
    d*(j*(A-j)) ≤ ∑ a, (S.sample a).stretch σ := by
  simp only [Comparison.stretch,S.fixed]
  rw [sum_comm]
  have he := sum_le_sum (s := (univ : Finset (Fin d))) fun i _ =>
    spread (fun a => place σ ((S.sample a).left i)) ((place_inj σ).comp (S.inject i))
      (place σ (S.right i)) hj
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using he

theorem split (k : ℕ) :
    d*(A-(n-depth n k)) ≤ ∑ a, ((S.sample a).crossing σ k).card := by
  simp only [Comparison.crossing,card_filter,S.fixed,side]
  rw [sum_comm]
  have he := sum_le_sum (s := (univ : Finset (Fin d))) fun i _ =>
    unlike (fun a => place σ ((S.sample a).left i)) ((place_inj σ).comp (S.inject i))
      (fun a => place_lt σ ((S.sample a).leftBound i)) k (place σ (S.right i))
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using he

include S in
theorem price_bound (hη : η.Calibrated) (hφ : Function.Injective φ) (hj : 2*j ≤ A) :
    (d:ℝ)*(j*((A:ℝ)-j)) ≤ (A:ℝ)*(price η (φ ∘ ordered f σ) n + (n+1:ℝ)) := by
  rw [← Nat.cast_sub (show j ≤ A by omega)]
  have he := Nat.cast_le (α := ℝ) |>.mpr (S.stretch σ hj)
  push_cast at he
  refine he.trans ?_
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    (sum_le_sum (s := (univ : Finset (Fin A))) fun a _ => (S.sample a).pay σ hη hφ)

include S in
theorem cut_bound (hη : η.Calibrated) (hφ : Function.Injective φ) (hk : k ≤ n) :
    (d:ℝ)*((A-(n-depth n k):ℕ):ℝ) ≤ (A:ℝ)*
      (η.pay (slice (φ ∘ ordered f σ) k (n-k)).rank + 1) := by
  have he := Nat.cast_le (α := ℝ) |>.mpr (S.split σ k)
  rw [Nat.cast_mul,Nat.cast_sum] at he
  refine he.trans ?_
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    (sum_le_sum (s := (univ : Finset (Fin A))) fun a _ => (S.sample a).rate σ k hη hφ hk)

end Slide

open QGCT.Catalog.Split (cells cells_length ending ending_length digits shape)

def raw (U : Word) (l m : ℕ) (i j : Name d) :=
  (U ++ encCNF (Control.pad l)) ++ Center.address i true ++
    encCNF (Control.pad m) ++ Center.address j false

theorem raw_frame (U : Word) (l m : ℕ) {i j : Name d} {u v : BitString d}
    (hi : digits i = List.ofFn u) (hj : digits j = List.ofFn v) :
    raw U l m i j = framed (U ++ encCNF (Control.pad l))
      (ending true ++ encCNF (Control.pad m)) (ending false) u v := by
  simp only [raw,Center.address,shape,hi,hj,framed,List.append_assoc]

def Tests (f : Word → Bool) (n d : ℕ) (c : Bool) (U : Word) :=
  ∀ l m : ℕ, 620 ≤ l → 620 ≤ m → U.length+16*d+38+l+m = n →
    ∀ i j : Name d, f (raw U l m i j) = c ↔ i = j

theorem Tests.frame {U : Word} (hf : Tests f n d c U) (hl : 620 ≤ L) (hm : 620 ≤ m)
    (he : U.length+16*d+38+L+m = n) (u v : BitString d) :
    f (framed (U ++ encCNF (Control.pad L)) (ending true ++ encCNF (Control.pad m))
      (ending false) u v) = c ↔ u = v := by
  obtain ⟨i,hi⟩ := QGCT.Catalog.Split.Paired.realizes _ (List.length_ofFn (f := u))
  obtain ⟨j,hj⟩ := QGCT.Catalog.Split.Paired.realizes _ (List.length_ofFn (f := v))
  rw [← raw_frame _ _ _ hi hj,hf _ _ hl hm he]
  rw [← List.ofFn_inj,← hi,← hj]
  exact QGCT.Catalog.Split.Paired.digits_inj.eq_iff.symm

theorem Tests.single {U : Word} (hf : Tests f n d c U) (hl : 620 ≤ L) (hm : 620 ≤ m)
    (he : U.length+16*d+38+L+m = n) :
    ∃ C : Comparison f n d c, ∀ i, C.left i = U.length+L+(8*i.val+7) ∧
      C.right i = n-(8*d+19)+(8*i.val+7) := by
  have hs : (U ++ encCNF (Control.pad L)).length+8*d+
      (ending true ++ encCNF (Control.pad m)).length+8*d+(ending false).length = n := by
    simp only [List.length_append,Control.pad_length hl,Control.pad_length hm,ending_length]
    omega
  refine ⟨of_frame _ _ _ hs (hf.frame hl hm he),fun i => ?_⟩
  simp only [of_frame,List.length_append,Control.pad_length hl,Control.pad_length hm,ending_length]
  exact ⟨trivial,by omega⟩

theorem Tests.slide {U : Word} (hf : Tests f n d c U)
    (hn : U.length+16*d+1278+A ≤ n) : Nonempty (Slide f n d A c) := by
  choose C hC using fun j : Fin A => hf.single (L := 620+j.val)
    (m := n-(U.length+16*d+38+(620+j.val))) (by omega) (by omega) (by omega)
  refine ⟨⟨C,?_,fun i => n-(8*d+19)+(8*i.val+7),fun j i => (hC j i).2⟩⟩
  intro i u v h
  dsimp only at h
  rw [(hC u i).1,(hC v i).1] at h
  exact Fin.ext (by omega)

theorem drop_pad (F : CNF ℕ) (l : ℕ) (x : Word) :
    encCNF F ++ encCNF (Control.pad l) ++ x ∈ sat.language ↔
      encCNF F ++ x ∈ sat.language := by
  rw [← concat,semantics,semantics,read_prefix,read_prefix]
  simp only [CNF.eval_append,Control.pad_eval,Bool.and_true]

theorem raw_sat {z : BitString r} (hr : r ≤ 2^b) (hd : b < d)
    (l m : ℕ) (i j : Name d) :
    raw (encCNF (units (rangeNames b r) z)) l m i j ∈ sat.language ↔ i ≠ j := by
  rw [raw,List.append_assoc _ _ (Center.address j false),
    List.append_assoc _ (Center.address i true),drop_pad]
  have he := table (r*(8*b+19)+(8*d+19+m)) (8*d+19) z i j hr hd
  rw [lhs,rhs,edge,edge,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,Nat.sub_self,
    show Control.pad 0 = [] from rfl,List.append_nil,concat,List.append_assoc] at he
  simpa only [Center.address,List.append_assoc] using he

theorem pin_tests {z : BitString r} (hf : Law f n c (first r) z)
    (hr : r ≤ 2^b) (hd : b < d) :
    Tests f n d c (encCNF (units (rangeNames b r) z)) := by
  intro l m hl hm he i j
  have ht : (raw (encCNF (units (rangeNames b r) z)) l m i j).length = n := by
    simp only [raw,List.length_append,Control.pad_length hl,Control.pad_length hm,
      Center.address_length]
    omega
  have hs := hf _ ht (fun w hw => by
    simp only [raw,List.append_assoc] at hw
    exact force_first (range_inj ..) hw)
  rw [raw_sat hr hd] at hs
  exact (not_iff_not.mp hs).symm

theorem Tests.price {U : Word} (hf : Tests f n d c U)
    (hη : η.Calibrated) (hφ : Function.Injective φ) (σ : Equiv.Perm (Fin n))
    (hd : 0 < d) (hn : U.length+32*d+1278 ≤ n) :
    4*(d:ℝ)^2 ≤ Line.price η (φ ∘ ordered f σ) n + (n+1:ℝ) := by
  obtain ⟨S⟩ := hf.slide (A := 16*d) (by omega)
  have h := S.price_bound σ hη hφ (j := 8*d) (by omega)
  push_cast at h
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 16*(d:ℝ))
  nlinarith only [h]

theorem Tests.cut {U : Word} (hf : Tests f n d c U)
    (hη : η.Calibrated) (hφ : Function.Injective φ) (σ : Equiv.Perm (Fin n))
    (hn : U.length+32*d+1278 ≤ depth n k) :
    16*(d:ℝ)^2 ≤ (n:ℝ)*(η.pay (slice (φ ∘ ordered f σ) k (n-k)).rank + 1) := by
  let A := n-(U.length+16*d+1278)
  have hk : k ≤ n := by unfold depth at hn;omega
  obtain ⟨S⟩ := hf.slide (A := A) (by unfold A;unfold depth at hn;omega)
  have ht : 16*d ≤ A-(n-depth n k) := by unfold A depth;unfold depth at hn;omega
  have hb : (16:ℝ)*d ≤ ((A-(n-depth n k):ℕ):ℝ) := by exact_mod_cast ht
  have hh := (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg d)).trans (S.cut_bound σ hη hφ hk)
  rw [show (d:ℝ)*(16*d) = 16*(d:ℝ)^2 by ring] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _))
    (add_nonneg (η.nonneg _) zero_le_one))

def allowance (r : ℕ) := pinCost r + 32*r.size + 1310

def payload (u r : ℕ) := (u-(pinCost r+1278))/32

theorem payload_bounds (hu : allowance r ≤ k) :
    r.size < payload k r ∧ pinCost r+32*payload k r+1278 ≤ k ∧
      k-allowance r ≤ 32*payload k r := by
  unfold allowance payload at *
  omega

theorem tests (hf : Cap f n M) (hs : M < 2^r) (hu : allowance r ≤ k) (hk : k ≤ n) :
    ∃ U, U.length = pinCost r ∧ Tests f n (payload k r) (f (blank n)) U := by
  have hr : r+1 ≤ 2^r.size := Nat.size_le.mp le_rfl
  have hh : (r+1)*(8*r.size+19)+24 ≤ n := by
    unfold allowance pinCost at hu
    rw [add_mul,one_mul]
    omega
  obtain ⟨z,hz⟩ := hf.law (by omega) (hf.uniform_first hr hh hs).1 (first r)
    (by simpa [BitString])
  exact ⟨_,range_length z (Nat.le_of_lt hr),
    pin_tests hz (Nat.le_of_lt hr) (payload_bounds hu).1⟩

theorem all_orders (hη : η.Calibrated) (hφ : Function.Injective φ)
    (hf : Cap f n M) (hs : M < 2^r) (σ : Equiv.Perm (Fin n)) :
    ((n-allowance r:ℕ):ℝ)^2 ≤ 256*(price η (φ ∘ ordered f σ) n + (n+1:ℝ)) := by
  by_cases hn : allowance r ≤ n
  · obtain ⟨U,hu,hT⟩ := tests hf hs hn le_rfl
    obtain ⟨hd,hb,hh⟩ := payload_bounds hn
    have hp := hT.price hη hφ σ (by omega) (by omega)
    have he : ((n-allowance r:ℕ):ℝ) ≤ 32*payload n r := by exact_mod_cast hh
    nlinarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) he 2,hp]
  rw [Nat.sub_eq_zero_of_le (by omega : n ≤ allowance r),Nat.cast_zero,zero_pow (by decide : 2 ≠ 0)]
  exact mul_nonneg (by norm_num) (add_nonneg (sum_nonneg (fun _ _ => η.nonneg _)) (by positivity))

theorem all_partitions (hη : η.Calibrated) (hφ : Function.Injective φ)
    (hf : Cap f n M) (hs : M < 2^r) (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    ((depth n k-allowance r:ℕ):ℝ)^2 ≤
      64*n*(η.pay (slice (φ ∘ ordered f σ) k (n-k)).rank + 1) := by
  by_cases hn : allowance r ≤ depth n k
  · obtain ⟨U,hu,hT⟩ := tests hf hs hn (by unfold depth;omega)
    obtain ⟨_,hb,hh⟩ := payload_bounds hn
    have hp := hT.cut hη hφ σ (k := k) (by omega)
    have he : ((depth n k-allowance r:ℕ):ℝ) ≤ 32*payload (depth n k) r := by exact_mod_cast hh
    nlinarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) he 2,hp]
  rw [Nat.sub_eq_zero_of_le (by omega : depth n k ≤ allowance r),
    Nat.cast_zero,zero_pow (by decide : 2 ≠ 0)]
  exact mul_nonneg (by positivity) (add_nonneg (η.nonneg _) zero_le_one)

end Layout

end Cut

end Suffix

end CloudGeometry

end QGCT.Cycles
