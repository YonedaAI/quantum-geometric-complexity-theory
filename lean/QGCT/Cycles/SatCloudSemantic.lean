module

public import QGCT.Cycles.SatCloudSpread
public import QGCT.Cycles.SatOrientationNegative
public import QGCT.Deletion.Empty
public import CslibFrontier.Computability.Complexity.Problems.TwoSAT.Completeness
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.PolyTime

/-!
# Raw-layout prices for arbitrary functions of the CNF truth table

The record at a raw cut recovers the entire Boolean function of the
assignment. Every scalar readout of that function has the same upper
bound. A readout detecting clashes of two opposite unit clauses also
satisfies matching leading lower bounds. A single clocked comparison
passes every prescribed finite prefix and a class of unrestricted
paired tests at every length, retaining a bounded prefix table.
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

namespace Semantic

open Summary

abbrev Table := (ℕ → Bool) → Bool

def table (x : Word) : Table := fun τ => CNF.eval τ (formula x)

def label (F : Table → Bool) := F ∘ table

def merge (i : Book q k) (j : Book q m) (t : Flags) : Table :=
  fun τ => CNF.eval τ (join (representative i) (representative j) t)

theorem merge_eq (hq : 1 ≤ q) (hx : x.length = k) (hy : y.length = m) :
    merge (record q k (left x)) (record q m (right (mode x) y)) (flags (mode x) y) =
      table (x ++ y) := by
  have hu : 8*(left x).cost ≤ k+11 := (left_cost x).trans (by omega)
  have hv : 8*(right (mode x) y).cost ≤ m+11 := by rw [← hy];exact right_cost _ _
  funext τ
  rw [table,merge,join_eq]
  exact (representative_same hq hu).joined (representative_same hq hv) _ τ

theorem rows (v : Table → K) (hq : 1 ≤ q) (k m : ℕ) :
    (slice (v ∘ table) k m).rank ≤ Fintype.card (Mode × Book q k) := by
  let A : Matrix (Mode × Book q k) (Config m) K :=
    Matrix.of fun i y => v (merge i.2 (record q m (right i.1 (List.ofFn y)))
       (flags i.1 (List.ofFn y)))
  let e (x : Config k) := (mode (List.ofFn x),record q k (left (List.ofFn x)))
  have he : slice (v ∘ table) k m = A.submatrix e id := by
    ext x y
    exact congrArg v (merge_eq hq
      (List.length_ofFn (f := x)) (List.length_ofFn (f := y))).symm
  rw [he]
  exact (Matrix.rank_submatrix_le_of_finite_width A e id).trans (rank_le_card_height _)

theorem columns (v : Table → K) (hq : 1 ≤ q) (k m : ℕ) :
    (slice (v ∘ table) k m).rank ≤ Fintype.card (Channels q m) := by
  let A : Matrix (Config k) (Channels q m) K :=
    Matrix.of fun x i => if mode (List.ofFn x) = i.1 then
      v (merge (record q k (left (List.ofFn x))) i.2.1 i.2.2) else 0
  have he : slice (v ∘ table) k m = A * V K q m := by
    ext x y
    let i : Channels q m := (mode (List.ofFn x),readout q (mode (List.ofFn x)) y)
    rw [Matrix.mul_apply,sum_eq_single_of_mem i (mem_univ _)]
    · change v (table (List.ofFn x ++ List.ofFn y)) = _
      unfold A
      rw [V,Matrix.of_apply,Matrix.of_apply,ite_eq_left rfl,ite_eq_left rfl,mul_one]
      exact congrArg v (merge_eq hq
        (List.length_ofFn (f := x)) (List.length_ofFn (f := y))).symm
    intro j _ hne
    unfold A
    rw [V,Matrix.of_apply,Matrix.of_apply]
    by_cases h : mode (List.ofFn x) = j.1
    · have hh : readout q j.1 y ≠ j.2 :=
        fun he => hne (Prod.ext h.symm (he.symm.trans (congrArg (fun a => readout q a y) h.symm)))
      rw [ite_eq_right hh,mul_zero]
    rw [ite_eq_right h,zero_mul]
  rw [he]
  exact (rank_mul_le_left ..).trans (rank_le_card_width _)

theorem rank (v : Table → K) (hq : 1 ≤ q) (k m : ℕ) :
    (slice (v ∘ table) k m).rank ≤ 2^Summary.bound q (min k m) := by
  unfold Summary.bound
  rw [pow_add]
  rcases le_total k m with h|h
  · refine (rows v hq k m).trans ?_
    rw [Fintype.card_prod,mode_card,book_card,min_eq_left h,mul_comm]
    exact Nat.mul_le_mul_left _ (by decide)
  refine (columns v hq k m).trans ?_
  rw [Fintype.card_prod,mode_card,Fintype.card_prod,book_card,flags_card,min_eq_right h]
  calc
    _ = 2^Summary.count q m * (324*8) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by decide)

theorem cut_upper (hη : η.Calibrated) (v : Table → K) (hq : 1 ≤ q) (n k : ℕ) :
    8*(q:ℝ)*η.pay (slice (v ∘ table) k (n-k)).rank ≤
      ((q:ℝ)+4)*depth n k + fees q := by
  refine (mul_le_mul_of_nonneg_left ((η.mono (rank v hq k (n-k))).trans_eq (hη _))
    (by positivity : 0 ≤ 8*(q:ℝ))).trans ?_
  exact_mod_cast bound_le q (depth n k)

theorem price_ceiling (hη : η.Calibrated) (v : Table → K) (hq : 1 ≤ q) (n : ℕ) :
    8*(q:ℝ)*price η (v ∘ table) n ≤ ((q:ℝ)+4)*area n + (n+1:ℝ)*fees q := by
  have ht := sum_le_sum (s := range (n+1)) fun k _ => cut_upper hη v hq n k
  simpa only [price,sum_add_distrib,← mul_sum,depth_real,sum_const,card_range,
    nsmul_eq_mul,Nat.cast_add,Nat.cast_one] using ht

def pair (i j : Name d) : Table :=
  fun τ => τ (number i) && !τ (number j)

def Resolves (F : Table → Bool) := ∀ {d : ℕ} (i j : Name d), F (pair i j) = false ↔ i = j

variable {F : Table → Bool}

theorem table_raw (l m : ℕ) (i j : Name d) : table (raw [] l m i j) = pair i j := by
  have hd (A : CNF ℕ) : formula (encCNF A) = A := by
    simpa [parse,frames_nil] using (read_prefix A [])
  funext τ
  rw [table,raw,List.nil_append,Center.address,Center.address,← concat,← concat,← concat,
    hd,CNF.eval_append,CNF.eval_append,CNF.eval_append,Control.pad_eval,Control.pad_eval]
  apply Bool.eq_iff_iff.mpr
  simp [eval_atom,pair]

theorem Resolves.tests (h : Resolves F) (n d : ℕ) : Tests (label F) n d false [] := by
  intro l m _ _ _ i j
  rw [label,Function.comp_apply,table_raw]
  exact h ..

theorem unshuffle {A : Type*} (g : Word → A) (n k : ℕ) (hk : k ≤ n) :
    slice (g ∘ read (1 : Equiv.Perm (Fin n))) k (n-k) = slice g k (n-k) := by
  ext x y
  refine congrArg g ?_
  obtain ⟨v,hv⟩ := QGCT.Catalog.Split.words
    (show (List.ofFn x ++ List.ofFn y).length = n by simp;omega)
  rw [← hv]
  apply congrArg List.ofFn
  funext i
  change (List.ofFn v).getD i.val false = v i
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn];exact i.isLt),List.getElem_ofFn]

theorem Resolves.central (h : Resolves F) (hd : 8*d+639 ≤ depth n k) :
    ∃ S : Comparison (label F) n d false, S.crossing 1 k = univ := by
  unfold depth at hd
  obtain ⟨S,hs⟩ := (h.tests n d).single (L := 620) (m := n-(16*d+658))
    (by decide) (by omega) (by simp;omega)
  refine ⟨S,?_⟩
  rw [Comparison.crossing]
  apply filter_true_of_mem
  intro i _
  have hw : S.left i < k := by rw [(hs i).1];simp;omega
  have ht : ¬ S.right i < k := by rw [(hs i).2];omega
  simp [side,place,S.leftBound,S.rightBound,hw,ht]

theorem Resolves.lower (h : Resolves F) (hη : η.Calibrated) (hφ : Function.Injective φ)
    (n k : ℕ) :
    (depth n k : ℝ) ≤ 8*η.pay (slice (φ ∘ label F) k (n-k)).rank + 654 := by
  by_cases hk : 639 ≤ depth n k
  · let d := (depth n k-639)/8
    obtain ⟨S,hs⟩ := h.central (n := n) (k := k) (d := d) (by unfold d;omega)
    have hkn : k ≤ n := by unfold depth at hk;omega
    have ht := S.rate 1 k hη hφ hkn
    rw [hs,card_univ,Fintype.card_fin,ordered,← Function.comp_assoc,unshuffle _ n _ hkn] at ht
    have he : (depth n k : ℝ) ≤ 8*d+646 := by
      exact_mod_cast (show depth n k ≤ 8*d+646 by unfold d;omega)
    linarith
  have he : (depth n k : ℝ) ≤ 654 := by exact_mod_cast (show depth n k ≤ 654 by omega)
  exact he.trans (le_add_of_nonneg_left (mul_nonneg (by norm_num) (η.nonneg _)))

theorem Resolves.price_floor (h : Resolves F) (hη : η.Calibrated)
    (hφ : Function.Injective φ) (n : ℕ) :
    (area n : ℝ) ≤ 8*price η (φ ∘ label F) n + (n+1:ℝ)*654 := by
  have ht := sum_le_sum (s := range (n+1)) fun k _ => h.lower hη hφ n k
  simpa only [price,depth_real,sum_add_distrib,← mul_sum,sum_const,card_range,
    nsmul_eq_mul,Nat.cast_add,Nat.cast_one] using ht

end Semantic


namespace Replay
open QGCT.Cycles.PrefixGeometry.Orientation
open Cslib.Complexity.UniformDiagonalization

variable {C : Clause ℕ} {F : CNF ℕ}

def taut (C : Clause ℕ) : Bool :=
  C.any fun l => C.any fun r => l.1 == r.1 && !(l.2 == r.2)

def two (C : Clause ℕ) : Clause ℕ :=
  C.take 1 ++ (C.filter fun l => !((C.take 1).any fun r => r == l)).take 1

def clean (C : Clause ℕ) : Clause ℕ :=
  if taut C then [(0,false),(0,true)] else two C

def clear (C : Clause ℕ) : Bool :=
  taut C || C.all fun l => (two C).any fun r => r == l

def guard (x : Word) := (formula x).all clear

def simple : Set Word := {x | (formula x).map clean ∈ TwoSAT}

theorem two_size (C : Clause ℕ) : (two C).length ≤ 2 := by
  rw [two,List.length_append,List.length_take,List.length_take]
  omega

theorem clean_size (C : Clause ℕ) : (clean C).length ≤ 2 := by
  rw [clean]
  split
  · decide
  exact two_size C

theorem taut_eval (h : taut C = true) (τ : ℕ → Bool) : Clause.eval τ C = true := by
  simp only [taut,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,
    Bool.not_eq_true',beq_eq_false_iff_ne] at h
  obtain ⟨⟨u,a⟩,hu,⟨v,b⟩,hv,he,hne⟩ := h
  change u = v at he
  subst v
  apply (Clause.eval_eq_true_iff ..).mpr
  by_cases h : τ u = a
  · exact ⟨_,hu,h⟩
  exact ⟨_,hv,by change τ u = b;change a ≠ b at hne;cases a <;> cases b <;> simp_all⟩

theorem clean_eval (h : clear C = true) (τ : ℕ → Bool) :
    Clause.eval τ (clean C) = Clause.eval τ C := by
  rw [clean]
  split
  · next ht =>
    rw [taut_eval ht]
    cases he : τ 0 <;> simp [Clause.eval,Literal.eval,he]
  next ht =>
    simp only [clear,ht,Bool.false_or,List.all_eq_true,List.any_eq_true,beq_iff_eq] at h
    apply Bool.eq_iff_iff.mpr
    rw [Clause.eval_eq_true_iff,Clause.eval_eq_true_iff]
    constructor
    · rintro ⟨l,hl,hv⟩
      refine ⟨l,?_,hv⟩
      rcases List.mem_append.mp hl with hl|hl
      · exact List.mem_of_mem_take hl
      exact (List.mem_filter.mp (List.mem_of_mem_take hl)).1
    rintro ⟨l,hl,hv⟩
    obtain ⟨m,hm,rfl⟩ := h _ hl
    exact ⟨m,hm,hv⟩

theorem simple_extends : Extends sat guard simple := by
  intro x hx
  have hc := List.all_eq_true.mp hx
  have hh : ∀ A ∈ (formula x).map clean, A.length ≤ 2 := by
    intro A ha
    obtain ⟨B,_,rfl⟩ := List.mem_map.mp ha
    exact clean_size B
  change (_ ∧ ∃ τ, CNF.eval τ ((formula x).map clean) = true) ↔ _
  rw [and_iff_right hh,semantics]
  apply exists_congr
  intro τ
  simp only [CNF.eval_eq_true_iff,List.forall_mem_map]
  exact forall_congr' fun C => forall_congr' fun h => by rw [clean_eval (hc C h)]

open ComputableInPolyTime

theorem taut_poly : ComputableInPolyTime taut (encClause encNat) encBool := by
  let e := encProd encNat encBool
  have h : ComputableInPolyTime (fun p : Literal ℕ × Literal ℕ =>
      p.1.1 == p.2.1 && !(p.1.2 == p.2.2)) (encProd e e) encBool := by
    unfold e
    fun_prop
  exact anyWith (anyWith h (snd (encClause encNat) e) (fst (encClause encNat) e)) id' id'

theorem two_poly : ComputableInPolyTime two (encClause encNat) (encClause encNat) := by
  unfold two
  fun_prop

theorem clear_poly : ComputableInPolyTime clear (encClause encNat) encBool := by
  have hm : ComputableInPolyTime (fun p : Clause ℕ × Literal ℕ => p.1.any fun r => r == p.2)
      (encProd (encClause encNat) (encProd encNat encBool)) encBool := by fun_prop
  exact taut_poly.bool_or' (allWith hm two_poly id')

theorem clean_poly : ComputableInPolyTime clean (encClause encNat) (encClause encNat) :=
  taut_poly.ite' (const _) two_poly

theorem guard_poly : Legal guard := by
  have hp : ComputableInPolyTime formula encBits encCNF := by unfold formula; fun_prop
  exact allWith (clear_poly.comp (snd encBool _)) (const false) hp

theorem simple_poly : simple ∈ Cslib.Complexity.P encBits := by
  have hp : ComputableInPolyTime formula encBits encCNF := by unfold formula; fun_prop
  have hm : ComputableInPolyTime (fun F : CNF ℕ => F.map clean) encCNF encCNF :=
    ComputableInPolyTime.map clean_poly
  exact (show PolyTimeReducible encBits encCNF simple TwoSAT from
    ⟨_,hm.comp hp,fun _ => Iff.rfl⟩).mem_P (NL_subset_P TwoSAT.mem_NL)

def Pairwise (C : Clause ℕ) :=
  ∀ u ∈ C, ∀ v ∈ C, ∀ w ∈ C, u=v ∨ u=w ∨ v=w

theorem pairwise_clear (h : Pairwise C) : clear C = true := by
  rw [clear,Bool.or_eq_true]
  right
  apply List.all_eq_true.mpr
  intro w hw
  cases C with
  | nil => simp at hw
  | cons u l =>
    refine List.any_eq_true.mpr ⟨w,?_,by simp⟩
    rw [two,List.mem_append]
    by_cases hw' : u = w
    · left
      simp [hw']
    right
    let D := (u::l).filter fun z => !(((u::l).take 1).any fun r => r == z)
    change w ∈ D.take 1
    have hm : w ∈ D := List.mem_filter.mpr ⟨hw,by simp [hw']⟩
    generalize hh : D = D' at *
    cases D' with
    | nil => simp at hm
    | cons v t =>
      have hv : v ∈ D := by rw [hh];exact List.mem_cons_self
      obtain ⟨hv,he⟩ := List.mem_filter.mp hv
      have hne : u ≠ v := by intro h';simp [h'] at he
      have he' : v = w := ((h u List.mem_cons_self v hv w hw).resolve_left hne).resolve_left hw'
      simp [he']

def Regular (F : CNF ℕ) := ∀ C ∈ F, clear C = true

theorem regular_of_pairwise (h : ∀ C ∈ F, taut C = true ∨ Pairwise C) : Regular F := by
  intro C hc
  rcases h C hc with h|h
  · simp [clear,h]
  exact pairwise_clear h

theorem Regular.append {G : CNF ℕ} (hf : Regular F) (hg : Regular G) : Regular (F ++ G) :=
  fun C hc => (List.mem_append.mp hc).elim (hf C) (hg C)

theorem regular_series {g : Fin r → CNF ℕ} (hg : ∀ i, Regular (g i)) :
    Regular (series g) := by
  intro C hc
  obtain ⟨G,hG,hC⟩ := List.mem_flatten.mp hc
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hG
  exact hg i _ hC

theorem regular_atom (v : ℕ) (b : Bool) : Regular (atom v b) := by
  intro C hc
  obtain rfl : C = [(v,b)] := List.mem_singleton.mp hc
  exact pairwise_clear (by simp [Pairwise])

theorem regular_units (V : Fin r → ℕ) (z : BitString r) : Regular (units V z) :=
  regular_series fun _ => regular_atom _ _

theorem regular_pad (k : ℕ) : Regular (Control.pad k) := by
  have h₁ : Regular Control.filler₁ := by
    intro C hc;obtain rfl := List.mem_singleton.mp hc;decide
  have h₂ : Regular Control.filler₂ := by
    intro C hc;obtain rfl := List.mem_singleton.mp hc;decide
  exact (regular_series fun _ => h₁).append (regular_series fun _ => h₂)

theorem regular_guard (h : Regular (formula x)) : guard x = true :=
  List.all_eq_true.mpr h

theorem guard_enc (h : Regular F) : guard (encCNF F) = true := by
  exact regular_guard (by rw [formula,cnfDecoder.decode_enc];exact h)

theorem raw_guard (V : Fin r → ℕ) (z : BitString r) (l m : ℕ) (i j : Name d) :
    guard (raw (encCNF (units V z)) l m i j) = true := by
  rw [raw,Center.address,Center.address,← concat,← concat,← concat,← concat]
  exact guard_enc (((((regular_units V z).append (regular_pad l)).append
    (regular_atom _ _)).append (regular_pad m)).append (regular_atom _ _))

open QGCT.Cycles.Switching

def screen (x : Word) := guard x || emptyClause x

theorem screen_poly : Legal screen := guard_poly.bool_or' emptyClause_time

theorem screen_extends : Extends sat screen simple := by
  intro x hx
  rw [screen,Bool.or_eq_true] at hx
  rcases hx with h|h
  · exact simple_extends x h
  have h0 : ([] : Clause ℕ) ∈ formula x := (emptyClause_iff x).mp h
  have he : x ∉ sat.language := QGCT.Deletion.EmptyClause.no h0
  refine iff_of_false ?_ he
  rintro ⟨_,τ,hτ⟩
  have hz : [] ∈ (formula x).map clean := List.mem_map.mpr ⟨[],h0,rfl⟩
  exact Bool.false_ne_true (List.all_eq_true.mp hτ [] hz)

def model (N : ℕ) := preserve screen_poly (max 100 N)

theorem keeps (N : ℕ) : Keeps screen N (model N) := preserved screen_poly N

theorem bounded (N : ℕ) : PrefixGeometry.Orientation.Bounded (model N) :=
  (PrefixGeometry.Orientation.bounded_iff _).mpr
    ((preserve_poly ..).mpr ⟨_,simple_poly,screen_extends⟩)

theorem contains (N : ℕ) (x : Word) (hx : x ∈ sat.language) : x ∈ (model N).language := by
  rw [model,preserve,adjusted_mem sat_length]
  exact fun _ => hx

theorem raw_check (N : ℕ) (V : Fin r → ℕ) (z : BitString r) (l m : ℕ)
    (i j : Name d) (w : Word) :
    (model N).check (raw (encCNF (units V z)) l m i j,w) =
      sat.check (raw (encCNF (units V z)) l m i j,w) :=
  (keeps N).promise _ (by simp [screen,raw_guard]) w

def changes (D : Description) (x : Word) := ∃ w, D.check (x,w) ≠ sat.check (x,w)

def error (D : Description) (n : ℕ) := QGCT.Deletion.density (changes D) n

theorem no_changes (N : ℕ) (hx : x.length ≤ N) : ¬changes (model N) x := by
  rintro ⟨w,hw⟩
  exact hw ((keeps N).first x hx w)

theorem error_zero {N : ℕ} (h : n ≤ N) : error (model N) n = 0 := by
  have hi : IsEmpty {x : QGCT.Deletion.Bits n // changes (model N) (List.ofFn x)} :=
    ⟨fun x => no_changes N (by rw [List.length_ofFn];exact h) x.property⟩
  rw [error,QGCT.Deletion.density,Fintype.card_eq_zero,Nat.cast_zero,zero_div]

theorem error_bound (N n : ℕ) : error (model N) n ≤ (7/8:ℝ)^(n/3) := by
  refine (QGCT.Deletion.density_mono ?_ n).trans (QGCT.Deletion.rarely_clear n)
  rintro x ⟨w,hw⟩ hx
  have he : emptyClause x = true := (emptyClause_iff _).mpr hx
  exact hw ((keeps N).promise x (by simp [screen,he]) w)

theorem shadow (N B : ℕ) :
    ∃ (D : Description) (i : ℕ), B ≤ i ∧ PrefixGeometry.Orientation.Bounded D ∧ Keeps screen N D ∧
      (∀ m, Matches D m i) ∧ (∀ m ≤ N, QGCT.Prefix.cutoff D m = QGCT.Prefix.cutoff sat m) ∧
      (∀ m, QGCT.Prefix.cutoff D m ≤ i+1) := by
  let D := model N
  have hb := bounded N
  have hk := keeps N
  obtain ⟨i,hi,he⟩ := exists_setOf_pIndexed_eq ((PrefixGeometry.Orientation.bounded_iff _).mp hb) B
  have hm : ∀ m, Matches D m i := (fixed_index D i).mpr he
  refine ⟨D,i,hi,hb,hk,hm,?_,fun m => (QGCT.Prefix.cutoff_le D _ _).mpr ⟨⟨i,by omega⟩,hm m⟩⟩
  intro m h
  exact PrefixGeometry.same_prefix_cutoff hk.length sat_length
    (fun x w hx _ => hk.first x (hx.trans h) w)

open Filter Topology

def loss (w : ℕ → ℝ) (D : Description) := ∑' n, w n * error D n

def Integrable (w : ℕ → ℝ) := (∀ n, 0 ≤ w n) ∧
  Summable (fun n => w n * (7/8:ℝ)^(n/3))

theorem loss_summable {w : ℕ → ℝ} (hw : Integrable w) (N : ℕ) :
    Summable (fun n => w n * error (model N) n) :=
  .of_nonneg_of_le
    (fun _ => mul_nonneg (hw.1 _) (QGCT.Deletion.density_nonneg _ _))
    (fun _ => mul_le_mul_of_nonneg_left (error_bound ..) (hw.1 _)) hw.2

theorem loss_tends_to_zero {w : ℕ → ℝ} (hw : Integrable w) :
    Tendsto (fun N : ℕ => loss w (model N)) atTop (𝓝 0) := by
  let g := fun n : ℕ => w n * (7/8:ℝ)^(n/3)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_sum_nat_add g) (fun N => ?_) (fun N => ?_)
  · exact tsum_nonneg fun n => mul_nonneg (hw.1 n) (QGCT.Deletion.density_nonneg _ _)
  have hf := loss_summable hw N
  rw [loss,← hf.sum_add_tsum_nat_add N,
    sum_eq_zero (fun i hi => by rw [error_zero (mem_range.mp hi).le,mul_zero]),zero_add]
  exact Summable.tsum_le_tsum
    (fun i => mul_le_mul_of_nonneg_left (error_bound N (i+N)) (hw.1 _))
    ((summable_nat_add_iff N).mpr hf) ((summable_nat_add_iff N).mpr hw.2)

theorem exponential : Integrable (fun n => (26/25:ℝ)^n) := by
  refine ⟨fun _ => by positivity,?_⟩
  have hs : Summable (fun n : ℕ => 2*(624/625:ℝ)^n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine hs.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
  have he : (7/8:ℝ)^(n/3) ≤ 2*(24/25:ℝ)^n := by
    calc
      _ ≤ ((24/25:ℝ)^3)^(n/3) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = (24/25:ℝ)^(3*(n/3)) := (pow_mul _ _ _).symm
      _ ≤ 2*(24/25:ℝ)^(3*(n/3)+2) := by
        rw [pow_add]
        nlinarith only [show 0 ≤ (24/25:ℝ)^(3*(n/3)) by positivity]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by norm_num)
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (26/25:ℝ)^n)).trans_eq ?_
  rw [mul_left_comm,← mul_pow]
  norm_num

theorem bit_test {N i : ℕ} (h : ∀ m, Matches (model N) m i)
    (z : BitString r) (hr : r ≤ 2^b) (hd : b < d) (l m : ℕ) (j j' : Name d) :
    raw (encCNF (units (rangeNames b r) z)) l m j j' ∈ QGCT.Uniform.Search.base i ↔
      j ≠ j' := by
  let x := raw (encCNF (units (rangeNames b r) z)) l m j j'
  have hx : screen x = true := by simp [screen,x,raw_guard]
  exact (h x.length x le_rfl).trans
    ((fixed_extends sat_length (keeps N).length (keeps N).promise x hx).trans
      (raw_sat hr hd _ _ _ _))

def missing : CNF ℕ :=
  [[(0,true),(1,true),(2,true)],[(0,true)],[(0,false)]]

theorem missing_unsat (τ : ℕ → Bool) : CNF.eval τ missing = false := by
  cases h : τ 0 <;> simp [missing,CNF.eval,Clause.eval,Literal.eval,h]

theorem pad_nonempty (l : ℕ) : [] ∉ Control.pad l := by
  intro h
  exact Bool.false_ne_true (List.all_eq_true.mp (Control.pad_eval l (fun _ => false)) [] h)

def forbidden (l : ℕ) (i : Name d) := missing ++ Control.pad l ++ atom (number i) true

theorem forbidden_not_covered (l : ℕ) (i : Name d) :
    screen (encCNF (forbidden l i)) = false ∧
    ¬ QGCT.Catalog.Split.Singletons (cnfDecoder.decode (encCNF (forbidden l i))) := by
  have ht : [(0,true),(1,true),(2,true)] ∈ forbidden l i := by
    simp [forbidden,missing]
  have hn : [] ∉ forbidden l i := by simp [forbidden,missing,atom,pad_nonempty]
  rw [screen,Bool.or_eq_false_iff,guard,formula,cnfDecoder.decode_enc]
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [Bool.eq_false_iff]
    exact fun h => (show clear [(0,true),(1,true),(2,true)] ≠ true by decide)
      (List.all_eq_true.mp h _ ht)
  · rw [Bool.eq_false_iff,ne_eq,emptyClause_iff,cnfDecoder.decode_enc]
    exact hn
  intro h
  have hh : (0,true) = ((1:ℕ),true) :=
    h _ ht _ List.mem_cons_self _ (by simp)
  exact absurd hh (by decide)

theorem forbidden_sat (l : ℕ) (i : Name d) : encCNF (forbidden l i) ∉ sat.language := by
  rw [semantics,formula,cnfDecoder.decode_enc]
  rintro ⟨τ,hτ⟩
  simp [forbidden,CNF.eval_append,missing_unsat] at hτ

theorem forbidden_length (hl : 620 ≤ L) (i : Name d) :
    (encCNF (forbidden L i)).length = (encCNF missing).length+L+(8*d+19) := by
  rw [forbidden,concat,concat,List.length_append,List.length_append,Control.pad_length hl,
    atom_length,number_length]
  omega

def deficit (n : ℕ) := (n-((encCNF missing).length+639))/8

def Exceptions (D : Description) (n : ℕ) :=
  ∃ Y : Name (deficit n) → Word, Function.Injective Y ∧
    ∀ i, (Y i).length = n ∧ (∃ G : CNF ℕ, encCNF G = Y i) ∧
      Y i ∈ D.language ∧ Y i ∉ sat.language

theorem mistakes {N : ℕ} (hn : max 100 N < n) (hu : (encCNF missing).length+639 ≤ n) :
    Exceptions (model N) n := by
  let l := n-((encCNF missing).length+(8*deficit n+19))
  have hl : 620 ≤ l := by unfold l deficit;omega
  have hy (i : Name (deficit n)) : (encCNF (forbidden l i)).length = n := by
    rw [forbidden_length hl]
    unfold l deficit
    omega
  refine ⟨fun i => encCNF (forbidden l i),?_,fun i => ⟨hy i,⟨_,rfl⟩,?_,forbidden_sat _ _⟩⟩
  · intro i j h
    apply number_inj
    have he := encCNF.injective h
    simp only [forbidden,List.append_cancel_left_eq,atom,List.cons.injEq,Prod.mk.injEq] at he
    exact he.1.1.1
  rw [model,preserve,adjusted_mem sat_length]
  intro h
  obtain ⟨h₁,h₂⟩ := forbidden_not_covered l i
  rw [cover_iff,h₁,hy] at h
  exact False.elim (h₂ ((h.resolve_left Bool.false_ne_true).resolve_left hn.not_ge))

structure Evidence (N B : ℕ) (w : ℕ → ℝ) (ε : ℝ) (D : Description) (i : ℕ) : Prop where
  outside : B ≤ i
  single : ∀ m, Matches D m i
  bounded : PrefixGeometry.Orientation.Bounded D
  prefix_eq : ∀ m ≤ N, QGCT.Prefix.cutoff D m = QGCT.Prefix.cutoff sat m
  price_le : ∀ m, QGCT.Prefix.cutoff D m ≤ i+1
  keeps : Keeps screen N D
  includes : ∀ x, x ∈ sat.language → x ∈ D.language
  correct : ∀ n, error D n ≤ (7/8:ℝ)^(n/3)
  finite_loss : Summable (fun n => w n * error D n)
  total : loss w D < ε
  canonical : ∀ᶠ n : ℕ in atTop, Exceptions D n
  tests : ∀ {d r b : ℕ}, ∀ z : BitString r, r ≤ 2^b → b < d → ∀ l m (j j' : Name d),
    raw (encCNF (units (rangeNames b r) z)) l m j j' ∈ QGCT.Uniform.Search.base i ↔ j ≠ j'

theorem replay (N B : ℕ) {w : ℕ → ℝ} (hw : Integrable w) {ε : ℝ} (hε : 0 < ε) :
    ∃ (D : Description) (i : ℕ), Evidence N B w ε D i := by
  obtain ⟨L,hL,hN⟩ := (((loss_tends_to_zero hw).eventually_lt_const hε).and
    (eventually_ge_atTop N)).exists
  let D := model L
  have hb := bounded L
  have hk := keeps L
  obtain ⟨i,hi,he⟩ := exists_setOf_pIndexed_eq ((PrefixGeometry.Orientation.bounded_iff _).mp hb) B
  have hm : ∀ m, Matches D m i := (fixed_index D i).mpr he
  refine ⟨D,i,hi,hm,hb,?_,fun m => (QGCT.Prefix.cutoff_le D _ _).mpr ⟨⟨i,by omega⟩,hm m⟩,
    ⟨hk.length,hk.promise,hk.single,fun x hx => hk.first x (hx.trans hN),hk.pairs,hk.orbit⟩,
    contains L,error_bound L,loss_summable hw L,hL,?_,fun z hr hd => bit_test hm z hr hd⟩
  · intro m h
    exact PrefixGeometry.same_prefix_cutoff hk.length sat_length
      (fun x w hx _ => hk.first x ((hx.trans h).trans hN) w)
  filter_upwards [eventually_gt_atTop (max 100 L),
    eventually_ge_atTop ((encCNF missing).length+639)] with n hn hu
  exact mistakes hn hu

theorem obstruction (K : Type*) [Field K] (N : ℕ) {w : ℕ → ℝ} (hw : Integrable w)
    {ε : ℝ} (hε : 0 < ε) :
    ¬ ∀ D : Description, Keeps screen N D → (∀ x, x ∈ sat.language → x ∈ D.language) →
      Summable (fun n => w n * error D n) → loss w D < ε →
      Tendsto (fun m => (grid D m m K).rank) atTop atTop := by
  intro h
  obtain ⟨D,i,hD⟩ := replay N 0 hw hε
  exact (rank_limit D K).mp (h D hD.keeps hD.includes hD.finite_loss hD.total)
    (QGCT.Prefix.polynomial D |>.mpr ⟨i+1,(compact D _).mpr ⟨⟨i,by omega⟩,
      (fixed_index D i).mp hD.single⟩⟩)

end Replay

end Layout

end Cut

end Suffix

end CloudGeometry

end QGCT.Cycles
