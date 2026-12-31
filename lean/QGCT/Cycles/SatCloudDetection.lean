module

public import QGCT.Cycles.SatCloudRungs
public import QGCT.Consistency.Duplicate
import Mathlib.Data.Nat.Choose.Sum

/-!
# A sharp growth rate for deletion conflicts under tautological extensions

A leading tautological clause can carry arbitrary raw bits. When the
report is invariant under such prefixes on long rows, one split conflict
yields a family at every larger clause count. The growth exponent reaches
the maximum permitted by the outer frame syntax. The original SAT
comparison table and the branching experiment have different behavior
on the same clocked candidate.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Finset Filter
open scoped Classical

namespace QGCT.Cycles.CloudGeometry.Suffix.Cut.Layout.Replay
namespace Detection

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing.MultiTapeTM QGCT.Prefix QGCT.Deletion
open QGCT.Consistency QGCT.Consistency.Duplicate
open QGCT.Cycles.PrefixGeometry.Orientation
open Cslib.Complexity.UniformDiagonalization

variable {N L B M c n k d p q : ℕ} {x y z u v : Word} {F : Set Word}

def head (z : Word) := token (0,true) ++ (token (0,false) ++ z)
def prepend (z x : Word) := delimit (head z) ++ x
def width := 2*((token (0,true)).length + (token (0,false)).length)+1

theorem prepend_length (z x : Word) :
    (prepend z x).length = width + 2*z.length + x.length := by
  simp only [prepend,width,List.length_append,length_delimit,head]
  omega

theorem prepend_eq {u v x y : Word} (he : prepend u x = prepend v y) :
    u = v ∧ x = y := by
  have h := congrArg undelimit he
  rw [prepend,prepend,undelimit_delimit_append,undelimit_delimit_append,head,head] at h
  have hu := List.append_cancel_left (List.append_cancel_left h)
  have hx := congrArg dropDelimited he
  rw [prepend,prepend,dropDelimited_delimit_append,dropDelimited_delimit_append] at hx
  exact ⟨hu,hx⟩

theorem parse_prepend (z x : Word) :
    formula (prepend z x) = ((0,true)::(0,false)::clause z)::formula x := by
  simp only [prepend,head,token,parse,frames_delimit_append,List.map_cons,clause]
  rfl

theorem clear_head (z : Word) : clear ((0,true)::(0,false)::clause z) = true := by
  simp [clear,taut]

theorem sat_prepend (z x : Word) : prepend z x ∈ sat.language ↔ x ∈ sat.language := by
  rw [semantics,semantics,parse_prepend]
  apply exists_congr
  intro τ
  rw [CNF.eval_cons,taut_eval (by simp [taut]),Bool.true_and]

/-- Invariance on rows whose length already reaches L. -/
def Stable (F : Set Word) (L : ℕ) :=
  ∀ x : Word, L ≤ x.length → ∀ z, prepend z x ∈ F ↔ x ∈ F

def Leaves (F : Set Word) := ∀ x, Thin x → Right F x

theorem sat_stable (L : ℕ) : Stable sat.language L := fun _ _ z => sat_prepend z _

theorem prefix_split (h : QGCT.Deletion.Split x y z) (u : Word) :
    QGCT.Deletion.Split (prepend u x) (prepend u y) (prepend u z) := by
  obtain ⟨hy,hz,P,Q,a,b,C,hx,hy',hz'⟩ := h
  refine ⟨hy.before _,hz.before _,((0,true)::(0,false)::clause u)::P,Q,a,b,C,?_,?_,?_⟩ <;>
    rw [parse_prepend] <;> simp only [hx,hy',hz',List.cons_append]

/-- Only split conflicts are counted and both children must be long. -/
def Conflict (F : Set Word) (L : ℕ) (x : Word) :=
  ∃ y z, QGCT.Deletion.Split x y z ∧ L ≤ y.length ∧ L ≤ z.length ∧
    ¬(x ∈ F ↔ y ∈ F ∨ z ∈ F)

theorem Conflict.prefix (h : Conflict F L x) (hs : Stable F L) (u : Word) :
    Conflict F L (prepend u x) := by
  obtain ⟨y,z,h,hy,hz,he⟩ := h
  have hx := hy.trans h.1.length.le
  refine ⟨_,_,prefix_split h u,by rw [prepend_length];omega,by rw [prepend_length];omega,?_⟩
  rwa [hs _ hx,hs _ hy,hs _ hz]

theorem Conflict.detect (h : Conflict F L x) : Detects F x := by
  obtain ⟨y,z,h,_,_,he⟩ := h
  exact Or.inr ⟨y,z,h,he⟩

theorem conflict_of_detect (h : Detects F x) (ha : Active c x) (hl : L ≤ c)
    (hf : Leaves F) : Conflict F L x := by
  obtain ⟨y,z,hh⟩ := detected.mp h
  obtain ⟨hy,hz⟩ := ha.children hh
  rcases hh with ⟨_,_,ht,he⟩|⟨hs,he⟩
  · exact False.elim (he ((hf _ ht).trans ht.correct))
  exact ⟨_,_,hs,hl.trans hy.lower,hl.trans hz.lower,he⟩

def words (n : ℕ) := univ.image (List.ofFn : (Fin n → Bool) → Word)

theorem words_card (n : ℕ) : (words n).card = 2^n := by
  rw [words,card_image_of_injective _ List.ofFn_injective]
  simp

theorem mem_words : x ∈ words n ↔ x.length = n := by
  constructor
  · intro h
    obtain ⟨v,_,rfl⟩ := mem_image.mp h
    exact List.length_ofFn
  rintro rfl
  exact mem_image.mpr ⟨x.get,mem_univ _,List.ofFn_get _⟩

def failures (F : Set Word) (L c n : ℕ) :=
  (layer F c n).filter (Conflict F L)

theorem mem_failures : x ∈ failures F L c n ↔
    x.length = n ∧ Active c x ∧ Conflict F L x := by
  rw [failures,mem_filter,mem_layer]
  exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.2⟩,fun h => ⟨⟨h.1,h.2.1,h.2.2.detect⟩,h.2.2⟩⟩

theorem prefix_active (h : Active c x) (u : Word) : Active (c+1) (prepend u x) := by
  have hc := h.1
  rw [Duplicate.clauses] at hc
  rw [Active,Duplicate.clauses,Duplicate.slots,parse_prepend,List.length_cons,hc,CNF.length_vars]
  simp only [List.map_cons,List.sum_cons,List.length_cons]
  exact ⟨trivial,by omega⟩

def group (F : Set Word) (L c p d i : ℕ) :=
  (words (d-i) ×ˢ failures F L c (p+2*i)).image fun w => prepend w.1 w.2

theorem group_card (F : Set Word) (L c p d i : ℕ) :
    (group F L c p d i).card = 2^(d-i) * (failures F L c (p+2*i)).card := by
  have hinj : Function.Injective (fun w : Word × Word => prepend w.1 w.2) :=
    fun _ _ he => Prod.ext (prepend_eq he).1 (prepend_eq he).2
  rw [group,card_image_of_injective _ hinj,card_product,words_card]

theorem disjoint_groups (F : Set Word) (L c p d : ℕ) :
    (↑(range (d+1)) : Set ℕ).PairwiseDisjoint (group F L c p d) := by
  intro i _ j _ hij
  apply Finset.disjoint_left.mpr
  intro w hw hw'
  obtain ⟨⟨v,x⟩,hx,rfl⟩ := mem_image.mp hw
  obtain ⟨⟨u,y⟩,hy,he⟩ := mem_image.mp hw'
  have hi := (mem_failures.mp (mem_product.mp hx).2).1
  have hj := (mem_failures.mp (mem_product.mp hy).2).1
  change x.length = _ at hi
  change y.length = _ at hj
  have h : y = x := (prepend_eq he).2
  subst y
  omega

theorem expansion (hs : Stable F L) (c p d : ℕ) :
    ∑ i ∈ range (d+1), 2^(d-i) * (failures F L c (p+2*i)).card ≤
      (failures F L (c+1) (p+width+2*d)).card := by
  simp_rw [← group_card]
  rw [← card_biUnion (disjoint_groups F L c p d)]
  apply card_le_card
  intro w hw
  obtain ⟨i,hi,hw⟩ := mem_biUnion.mp hw
  obtain ⟨⟨v,x⟩,hx,rfl⟩ := mem_image.mp hw
  obtain ⟨hv,hx⟩ := mem_product.mp hx
  have hv : v.length = d-i := mem_words.mp hv
  obtain ⟨hl,ha,hf⟩ := mem_failures.mp hx
  change x.length = _ at hl
  refine mem_failures.mpr ⟨?_,prefix_active ha _,hf.prefix hs _⟩
  change (prepend v x).length = _
  rw [prepend_length]
  have := mem_range.mp hi
  omega

/-- Splitting d bits between k+1 tautological prefixes gives exactly
the stars-and-bars multiplicity, with all spellings distinct. -/
theorem amplified (hs : Stable F L) (hx : x ∈ failures F L c p) (k d : ℕ) :
    (d+k).choose k * 2^d ≤
      (failures F L (c+(k+1)) (p+(k+1)*width+2*d)).card := by
  induction k generalizing d with
  | zero =>
    simp only [zero_add,one_mul,Nat.choose_zero_right]
    apply le_trans _ (expansion hs c p d)
    have hi := single_le_sum (f := fun i => 2^(d-i)*(failures F L c (p+2*i)).card)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.zero_lt_succ d))
    simp only [Nat.sub_zero,mul_zero,add_zero] at hi
    exact le_trans (Nat.le_mul_of_pos_right _ (card_pos.mpr ⟨x,hx⟩)) hi
  | succ k ih =>
    rw [add_mul (k+1) 1 width,one_mul,← add_assoc p,← add_assoc c,← add_assoc d,← Nat.sum_range_add_choose,
      Finset.sum_mul]
    apply le_trans _ (expansion hs (c+(k+1)) (p+(k+1)*width) d)
    apply sum_le_sum
    intro i hi
    have hm := Nat.le_of_lt_succ (mem_range.mp hi)
    apply le_trans _ (Nat.mul_le_mul_left (2^(d-i)) (ih i))
    rw [mul_left_comm,← pow_add,Nat.sub_add_cancel hm]

theorem many (hs : Stable F L) (hx : x ∈ failures F L c p) (k d : ℕ) :
    (d+k).choose k * 2^d ≤ (layer F (c+(k+1)) (p+(k+1)*width+2*d)).card :=
  (amplified hs hx k d).trans (card_le_card (filter_subset _ _))

/-! ## Syntax gives a matching upper bound on the exponential rate. -/

def spellings (c n : ℕ) := (words n).filter fun x => (frames x).length = c

theorem mem_spellings :
    x ∈ spellings c n ↔ x.length = n ∧ (frames x).length = c := by
  rw [spellings,mem_filter,mem_words]

def endings : Finset Word := {[],[false],[true]}

theorem end_form (h : dropDelimited x = []) :
    ∃ u ∈ endings, x = QGCT.First.tag (undelimit x) ++ u := by
  obtain ⟨u,he,hu,h'⟩ := tail_form x
  refine ⟨u,?_,he⟩
  rw [h] at h'
  match u with
  | [] | [true] => simp [endings]
  | false::v => change v = [] at h'; simp [h',endings]
  | true::b::v => exact False.elim (List.cons_ne_nil _ _ hu)

theorem ending_length (h : x ∈ endings) : x.length ≤ 1 := by
  simp only [endings,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl <;> decide

theorem one_frame (n : ℕ) : (spellings 1 n).card ≤ 3*2^(n/2) := by
  let S := endings ×ˢ words (n/2)
  have hh : spellings 1 n ⊆ S.image (fun t => QGCT.First.tag t.2 ++ t.1) := by
    intro x hx
    obtain ⟨hn,hc⟩ := mem_spellings.mp hx
    have hne : x ≠ [] := by rintro rfl; simp at hc
    rw [frames_of_ne_nil hne,List.length_cons] at hc
    have hd : dropDelimited x = [] := by
      by_contra hh
      rw [frames_of_ne_nil hh,List.length_cons] at hc
      omega
    obtain ⟨u,hu,he⟩ := end_form hd
    have hm := congrArg List.length he
    rw [List.length_append,Duplicate.tag_size] at hm
    have ht := ending_length hu
    exact mem_image.mpr ⟨⟨u,undelimit x⟩,mem_product.mpr ⟨hu,mem_words.mpr (by
      change (undelimit x).length = n/2
      omega)⟩,he.symm⟩
  apply (card_le_card hh).trans
  apply card_image_le.trans
  unfold S
  rw [card_product,words_card,show endings.card = 3 by decide]

def starts (c n i : ℕ) :=
  (words i ×ˢ spellings c (n-(2*i+1))).image fun t => delimit t.1 ++ t.2

theorem recursive_count (c n : ℕ) :
    (spellings (c+2) n).card ≤
      ∑ i ∈ range (n/2+1), 2^i * (spellings (c+1) (n-(2*i+1))).card := by
  have hh : spellings (c+2) n ⊆
      (range (n/2+1)).biUnion (starts (c+1) n) := by
    intro x hx
    obtain ⟨hn,hc⟩ := mem_spellings.mp hx
    have hne : x ≠ [] := by rintro rfl; simp at hc
    rw [frames_of_ne_nil hne,List.length_cons] at hc
    have hd : dropDelimited x ≠ [] := by
      intro hh
      rw [hh,frames_nil,List.length_nil] at hc
      omega
    have he := QGCT.Deletion.full hd
    have hm := congrArg List.length he
    rw [List.length_append,length_delimit] at hm
    refine mem_biUnion.mpr ⟨(undelimit x).length,mem_range.mpr (by omega),?_⟩
    exact mem_image.mpr ⟨⟨undelimit x,dropDelimited x⟩,mem_product.mpr ⟨mem_words.mpr rfl,
      mem_spellings.mpr (by dsimp;omega)⟩,he.symm⟩
  refine (card_le_card hh).trans (card_biUnion_le.trans (sum_le_sum ?_))
  intro i _
  unfold starts
  apply card_image_le.trans
  rw [card_product,words_card]

theorem ceiling (c n : ℕ) :
    (spellings (c+1) n).card ≤ 3*(n/2+1)^c*2^(n/2) := by
  induction c generalizing n with
  | zero => simpa using one_frame n
  | succ c ih =>
    apply (recursive_count c n).trans
    have hu (i : ℕ) (hi : i ∈ range (n/2+1)) :
        2^i * (spellings (c+1) (n-(2*i+1))).card ≤ 3*(n/2+1)^c*2^(n/2) := by
      apply (Nat.mul_le_mul_left _ (ih _)).trans
      rw [mul_left_comm,← pow_add]
      apply Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      apply Nat.pow_le_pow_right (by decide)
      have := mem_range.mp hi
      omega
    refine (sum_le_sum hu).trans_eq ?_
    rw [sum_const,card_range,smul_eq_mul,pow_succ]
    ring

theorem upper (F : Set Word) (c n : ℕ) :
    (layer F (c+1) n).card ≤ 3*(n/2+1)^c*2^(n/2) := by
  refine le_trans (card_le_card ?_) (ceiling c n)
  intro x hx
  obtain ⟨hn,⟨hc,_⟩,_⟩ := mem_layer.mp hx
  rw [Duplicate.clauses,parse,List.length_map] at hc
  exact mem_spellings.mpr ⟨hn,hc⟩

/-! ## The exponential threshold, even after any fixed polynomial discount. -/

def mass (F : Set Word) (c r : ℕ) (q : ℝ) (n : ℕ) :=
  (layer F c n).card / ((n:ℝ)+1)^r * q^n

theorem mass_nonneg (F : Set Word) (c r : ℕ) {q : ℝ} (hq : 0 ≤ q) (n : ℕ) :
    0 ≤ mass F c r q n := by unfold mass; positivity

theorem syntax_bound (F : Set Word) (c n : ℕ) :
    (layer F c n).card ≤ 3*(n+1)^c*2^(n/2) := by
  cases c with
  | zero =>
    have he : layer F 0 n = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨_,⟨hc,ha⟩,_⟩ := mem_layer.mp hx
      have hh : formula x = [] := List.length_eq_zero_iff.mp hc
      simp [Duplicate.slots,hh,CNF.length_vars] at ha
    rw [he,card_empty]
    exact Nat.zero_le _
  | succ c =>
    refine (upper F c n).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_))
    exact (Nat.pow_le_pow_left (by omega : n/2+1 ≤ n+1) c).trans
      (Nat.pow_le_pow_right (by omega) (by omega))

theorem light (F : Set Word) (c r : ℕ) {q : ℝ} (hq : 0 ≤ q) (h : 2*q^2 < 1) :
    Summable (mass F c r q) := by
  let u := Real.sqrt 2 * q
  have hu : 0 ≤ u := by unfold u; positivity
  have h1 : u < 1 := by
    have he : u^2 = 2*q^2 := by unfold u; rw [mul_pow,Real.sq_sqrt (by norm_num)]
    nlinarith
  have hs : Summable (fun n : ℕ => (n:ℝ)^c * u^n) :=
    summable_pow_mul_geometric_of_norm_lt_one c (by rwa [Real.norm_eq_abs,abs_of_nonneg hu])
  have hp : Summable (fun n : ℕ => 3*((n:ℝ)+1)^c*u^n) := by
    by_cases hz : u = 0
    · simp only [hz]
      apply (summable_nat_add_iff 1).mp
      simp
    have ht := ((summable_nat_add_iff 1).mpr hs).mul_left (3/u)
    apply ht.congr
    intro n
    push_cast
    rw [pow_succ]
    field_simp
  apply hp.of_nonneg_of_le (mass_nonneg F c r hq)
  intro n
  have hw : (2:ℝ)^(n/2) ≤ (Real.sqrt 2)^n := by
    calc
      _ = (Real.sqrt 2)^(2*(n/2)) := by rw [pow_mul,Real.sq_sqrt (by norm_num)]
      _ ≤ _ := pow_le_pow_right₀ (Real.one_le_sqrt.mpr (by norm_num))
        (by omega)
  have hd : 1 ≤ ((n:ℝ)+1)^r := one_le_pow₀ (by simp)
  unfold mass u
  rw [mul_pow,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine (div_le_self (by positivity) hd).trans ?_
  have hc : ((layer F c n).card:ℝ) ≤ 3*((n:ℝ)+1)^c * 2^(n/2) := by
    exact_mod_cast syntax_bound F c n
  exact hc.trans (mul_le_mul_of_nonneg_left hw (by positivity))

def Rich (F : Set Word) (c r : ℕ) :=
  ∃ p k : ℕ, r < k ∧ ∀ d : ℕ, (d+k).choose k * 2^d ≤ (layer F c (p+2*d)).card

theorem rich_tail (hs : Stable F L) (hx : x ∈ failures F L c p) (r : ℕ) :
    ∀ b ≥ c+r+2, Rich F b r := by
  intro b hb
  let k := b-c-1
  have he : b = c+(k+1) := by unfold k; omega
  rw [he]
  exact ⟨p+(k+1)*width,k,by unfold k;omega,many hs hx k⟩

theorem choose_growth {r : ℕ} (hr : r < k)
    (hd : B*(p+2)^r*k.factorial ≤ d+1) :
    B*(p+2*d+1)^r ≤ (d+k).choose k := by
  have h := Nat.pow_sub_le_descFactorial (d+k) k
  rw [show d+k+1-k = d+1 by omega,Nat.descFactorial_eq_factorial_mul_choose] at h
  apply Nat.le_of_mul_le_mul_left _ k.factorial_pos
  calc
    _ ≤ k.factorial*(B*((p+2)*(d+1))^r) := by
      gcongr
      nlinarith
    _ = B*(p+2)^r*k.factorial*(d+1)^r := by rw [mul_pow]; ring
    _ ≤ (d+1)*(d+1)^r := Nat.mul_le_mul_right _ hd
    _ = (d+1)^(r+1) := (pow_succ' _ _).symm
    _ ≤ (d+1)^k := Nat.pow_le_pow_right (by omega) hr
    _ ≤ _ := h

theorem mass_lower {r : ℕ} {q : ℝ} (hq : 0 ≤ q) (h : 1 ≤ 2*q^2)
    (hc : B*(p+2*d+1)^r ≤ (d+k).choose k)
    (hl : (d+k).choose k * 2^d ≤ (layer F c (p+2*d)).card) :
    (B:ℝ)*q^p ≤ mass F c r q (p+2*d) := by
  have hu : ((B:ℝ)*2^d)*(((p+2*d:ℕ):ℝ)+1)^r ≤ (layer F c (p+2*d)).card := by
    rw [mul_right_comm]
    exact_mod_cast (Nat.mul_le_mul_right (2^d) hc).trans hl
  have hv := (le_div_iff₀ (by positivity : 0 < (((p+2*d:ℕ):ℝ)+1)^r)).mpr hu
  calc
    _ ≤ (B:ℝ)*q^p * (2*q^2)^d := le_mul_of_one_le_right (by positivity) (one_le_pow₀ h)
    _ = ((B:ℝ)*2^d) * q^(p+2*d) := by rw [pow_add,pow_mul,mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hv (by positivity)

theorem line_growth {r : ℕ} (hk : r < k)
    (hl : ∀ d, (d+k).choose k * 2^d ≤ (layer F c (p+2*d)).card)
    {q : ℝ} (hq : 0 ≤ q) (h : 1 ≤ 2*q^2) :
    Tendsto (fun d => mass F c r q (p+2*d)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro a
  have hpos : 0 < q := by nlinarith
  obtain ⟨B,hB⟩ := exists_nat_gt (a / q^p)
  filter_upwards [eventually_ge_atTop (B*(p+2)^r*k.factorial)] with d hd
  exact ((div_lt_iff₀ (by positivity : 0 < q^p)).mp hB).le.trans
    (mass_lower hq h (choose_growth hk (hd.trans (Nat.le_succ d))) (hl d))

theorem Rich.subsequence {r : ℕ} (hr : Rich F c r) {q : ℝ}
    (hq : 0 ≤ q) (h : 1 ≤ 2*q^2) :
    ∃ p : ℕ, Tendsto (fun d => mass F c r q (p+2*d)) atTop atTop := by
  obtain ⟨p,k,hk,hl⟩ := hr
  exact ⟨p,line_growth hk hl hq h⟩

/-- Exact threshold on a rich layer. This is a sum over raw lengths
at a *fixed* decoded clause count. -/
theorem Rich.threshold {r : ℕ} (hr : Rich F c r) {q : ℝ} (hq : 0 ≤ q) :
    Summable (mass F c r q) ↔ 2*q^2 < 1 := by
  refine ⟨fun hs => ?_,light F c r hq⟩
  by_contra! h
  obtain ⟨p,hp⟩ := hr.subsequence hq h
  have ht : Tendsto (fun d : ℕ => p+2*d) atTop atTop := by
    refine tendsto_atTop.mpr fun n => ?_
    filter_upwards [eventually_ge_atTop n] with d hd
    omega
  obtain ⟨d,hd,he⟩ := ((hp.eventually (eventually_ge_atTop (1:ℝ))).and
    ((hs.tendsto_atTop_zero.comp ht).eventually_lt_const (show (0:ℝ) < 1 by norm_num))).exists
  exact hd.not_gt he

theorem Rich.diverges {r : ℕ} (hr : Rich F c r) {q : ℝ} (hq : 0 ≤ q) (h : 1 ≤ 2*q^2) :
    Tendsto (fun m => ∑ n ∈ range m, mass F c r q n) atTop atTop :=
  (not_summable_iff_tendsto_nat_atTop_of_nonneg (mass_nonneg F c r hq)).mp
    (fun hs => h.not_gt ((hr.threshold hq).mp hs))

/-! ## A single clause-count measurement controls a whole prefix. -/

theorem wrong_active (hf : Leaves F) (hw : ¬Right F x) :
    Active (Duplicate.clauses x) x := by
  obtain ⟨y,z,hs⟩ := split_exists (show ¬Thin x from fun ht => hw (hf _ ht))
  obtain ⟨_,_,ha,_,he,_⟩ := split_count hs
  exact ⟨rfl,by omega⟩

theorem lift_error (hs : Stable F L) (hf : Leaves F) (hx : L ≤ x.length)
    (hw : ¬Right F x) {b : ℕ} (hb : Duplicate.clauses x ≤ b) :
    ∃ y, Active b y ∧ L ≤ y.length ∧ ¬Right F y := by
  induction b,hb using Nat.le_induction with
  | base => exact ⟨x,wrong_active hf hw,hx,hw⟩
  | succ b _ ih =>
    obtain ⟨y,ha,hy,hw⟩ := ih
    exact ⟨prepend [] y,prefix_active ha _,by rw [prepend_length];omega,fun he =>
      hw (((hs _ hy []).symm.trans he).trans (sat_prepend [] y))⟩

theorem tail_of_error (hs : Stable F L) (hf : Leaves F) (hx : L ≤ x.length)
    (hw : ¬Right F x) (r : ℕ) :
    ∀ c ≥ max L (Duplicate.clauses x) + r + 2, Rich F c r := by
  obtain ⟨y,ha,_,hy⟩ := lift_error hs hf hx hw (le_max_right L _)
  obtain ⟨p,_,z,hz⟩ := (Duplicate.burst ha hy).nonempty 0
  have hd := mem_layer.mp hz
  exact rich_tail hs (x := z) (p := p)
    (mem_filter.mpr ⟨hz,conflict_of_detect hd.2.2 hd.2.1 (le_max_left ..) hf⟩) r

/-- At the critical rate, even one summable layer excludes every
sufficiently long error having at most c-r-2 clauses. -/
theorem recover (hs : Stable F L) (hf : Leaves F) {r : ℕ} {q : ℝ}
    (hq : 0 ≤ q) (h : 1 ≤ 2*q^2) (hc : L+r+2 ≤ c)
    (hm : Summable (mass F c r q)) (hx : L ≤ x.length)
    (hb : Duplicate.clauses x+r+2 ≤ c) : Right F x := by
  by_contra hw
  have ht := tail_of_error hs hf hx hw r c (by omega)
  exact h.not_gt ((ht.threshold hq).mp hm)

theorem no_tail (hr : ∀ x : Word, L ≤ x.length → Right F x) (hc : L ≤ c)
    (n : ℕ) : layer F c n = ∅ := by
  rcases Duplicate.dichotomy F c with h|h
  · exact h n
  obtain ⟨x,ha,hw⟩ := (Duplicate.burst_iff F c).mp h
  exact False.elim (hw (hr _ (hc.trans ha.lower)))

/-- The hypothesis preventing the discrepancy is cofinal convergence
at one critical or heavier weight. This is equivalent to correctness
on every row at or beyond the stability threshold. -/
theorem recovery_iff (hs : Stable F L) (hf : Leaves F) (r : ℕ) {q : ℝ}
    (hq : 0 ≤ q) (h : 1 ≤ 2*q^2) :
    (∃ᶠ c : ℕ in atTop, Summable (mass F c r q)) ↔
      ∀ x : Word, L ≤ x.length → Right F x := by
  constructor
  · intro ht x hx
    obtain ⟨c,hm,hc⟩ := (ht.and_eventually
      (eventually_ge_atTop (max L (Duplicate.clauses x)+r+2))).exists
    exact recover hs hf hq h (by omega) hm hx (by omega)
  intro hr
  apply Eventually.frequently
  filter_upwards [eventually_ge_atTop L] with c hc
  have he : mass F c r q = fun _ => 0 := by
    funext n
    simp [mass,no_tail hr hc n]
  rw [he]
  exact summable_zero

theorem true_leaves : Leaves sat.language := fun _ _ => Iff.rfl

theorem characterization (r : ℕ) {q : ℝ} (hq : 0 ≤ q) (h : 1 ≤ 2*q^2) :
    YonedaAI.UniformGoal ↔ ∀ i L, Stable (QGCT.Uniform.Search.base i) L →
      Leaves (QGCT.Uniform.Search.base i) →
      ∀ᶠ c : ℕ in atTop, ¬Summable (mass (QGCT.Uniform.Search.base i) c r q) := by
  constructor
  · intro hg i L hs hf
    obtain ⟨x,hx,hw⟩ := wrong_long hg (QGCT.Uniform.Search.base_poly i) L
    exact (eventually_ge_atTop _).mono fun c hc hm =>
      h.not_gt (((tail_of_error hs hf hx hw r c hc).threshold hq).mp hm)
  intro hg
  rw [uniform_sat]
  intro hp
  obtain ⟨i,hi⟩ := QGCT.Uniform.Search.exhaustive hp
  specialize hg i 0
  rw [hi] at hg
  have he := (recovery_iff (sat_stable 0) true_leaves r hq h).mpr (fun _ _ => Iff.rfl)
  exact he (hg (sat_stable 0) true_leaves)

open AllAnswers

/-- Actual prefix matching follows from a single local convergence test
plus the shorter rows below the stability threshold. -/
theorem recover_prefix {i : ℕ} (hs : Stable (QGCT.Uniform.Search.base i) L)
    (hf : Leaves (QGCT.Uniform.Search.base i))
    (hshort : ∀ x : Word, x.length < L → Right (QGCT.Uniform.Search.base i) x)
    {r : ℕ} {q : ℝ} (hq : 0 ≤ q) (h : 1 ≤ 2*q^2) (hc : N+r+2 ≤ c)
    (hm : Summable (mass (QGCT.Uniform.Search.base i) c r q)) : Matches sat N i := by
  intro x hx
  rcases lt_or_ge x.length L with hl|hl
  · exact hshort _ hl
  have hu := QGCT.Prefix.parts x
  exact recover hs hf hq h (by omega) hm hl (by
    rw [Duplicate.clauses,parse,List.length_map]
    omega)

/-- If a pair of adjacent growth budgets fails to link, every cheaper
program that survives the old prefix and is stable from the next length
has an explicit lower bound on *each* sufficiently large clause layer.
The clause threshold is independent of the particular program. -/
theorem failed_link (hn : ¬Linked N (fork sat N) (fork sat (N+1))) {i : ℕ}
    (hi : i+1 < fork sat N) (hm : Matches sat N i)
    (hs : Stable (QGCT.Uniform.Search.base i) L) (hl : L ≤ N+1)
    (hf : Leaves (QGCT.Uniform.Search.base i)) (r : ℕ) :
    ∀ c ≥ N+r+3, Rich (QGCT.Uniform.Search.base i) c r := by
  have hh : ¬ Matches sat (N+1) i := fun h => hn ⟨i,hi,
    fun x hx => (h x hx).trans (fork_matches sat (N+1) x hx).symm⟩
  unfold Matches at hh
  obtain ⟨x,hx⟩ := not_forall.mp hh
  have hlen : x.length ≤ N+1 := by
    by_contra he
    exact hx (fun h => False.elim (he h))
  have hw : ¬Right (QGCT.Uniform.Search.base i) x := fun h => hx (fun _ => h)
  have he : x.length = N+1 := by
    have : ¬x.length ≤ N := fun h => hw (hm _ h)
    omega
  have hu := QGCT.Prefix.parts x
  intro c hc
  apply tail_of_error hs hf (x := x) (by omega) hw r c
  rw [Duplicate.clauses,parse,List.length_map]
  omega

/-- Conversely, one summable layer for any such program links the
two growth budgets. -/
theorem link_of_convergence {i : ℕ}
    (hi : i+1 < fork sat N) (hm : Matches sat N i)
    (hs : Stable (QGCT.Uniform.Search.base i) L) (hl : L ≤ N+1)
    (hf : Leaves (QGCT.Uniform.Search.base i)) {r : ℕ} {q : ℝ}
    (hq : 0 ≤ q) (h : 1 ≤ 2*q^2) (hc : N+r+3 ≤ c)
    (ht : Summable (mass (QGCT.Uniform.Search.base i) c r q)) :
    Linked N (fork sat N) (fork sat (N+1)) := by
  by_contra hn
  exact h.not_gt (((failed_link hn hi hm hs hl hf r c hc).threshold hq).mp ht)

/-! ## An easy replay invariant under all leading tautological clauses -/

open QGCT.Cycles.Switching
open QGCT.Catalog.Split (atom atom_length concat Name number number_length number_inj)
open QGCT.Catalog.Split.Parity

def reduce (φ : CNF ℕ) := φ.filter fun C => !taut C

def canonicalCore (x : Word) := encCNF (reduce (formula x))

theorem reduced_eval (φ : CNF ℕ) (τ : ℕ → Bool) :
    CNF.eval τ (reduce φ) = CNF.eval τ φ := by
  induction φ with
  | nil => rfl
  | cons C φ ih =>
    cases ht : taut C with
    | false => simp [reduce,ht,CNF.eval_cons] at ih ⊢; simp [ih]
    | true => simpa [reduce,ht,CNF.eval_cons,taut_eval ht] using ih

theorem core_sat (x : Word) : canonicalCore x ∈ sat.language ↔ x ∈ sat.language := by
  rw [semantics,semantics,canonicalCore,decode]
  simp only [reduced_eval]

theorem core_poly : ComputableInPolyTime canonicalCore encBits encBits := by
  have hp : ComputableInPolyTime formula encBits encCNF := by unfold formula; fun_prop
  have hm : ComputableInPolyTime reduce encCNF encCNF :=
    ComputableInPolyTime.filter (ComputableInPolyTime.bool_not.comp taut_poly)
  exact (hm.comp hp).encoding_comp

def cap (N : ℕ) := univ.sup fun i : QGCT.Prefix.Input (max 100 N) =>
  (canonicalCore (QGCT.Prefix.word _ i)).length

theorem cap_covers (hx : x.length ≤ max 100 N) : (canonicalCore x).length ≤ cap N := by
  obtain ⟨i,rfl⟩ := QGCT.Prefix.includes _ _ hx
  exact le_sup (f := fun j => (canonicalCore (QGCT.Prefix.word _ j)).length) (mem_univ i)

/-- Preserve all screened rows, and every spelling of each short core. -/
def protectedRow (N : ℕ) (x : Word) :=
  screen x || decide ((canonicalCore x).length ≤ cap N)

theorem protected_poly (N : ℕ) : Legal (protectedRow N) :=
  screen_poly.bool_or' (ComputableInPolyTime.unary_le'
    (ComputableInPolyTime.length_bits.comp core_poly) (.const _))

theorem extends_protected (N : ℕ) :
    ∃ L ∈ Cslib.Complexity.P encBits, Extends sat (protectedRow N) L := by
  let E := {x : Word | x.length ≤ cap N ∧ x ∈ sat.language}
  have hs : E.Finite := (Set.finite_range (QGCT.Prefix.word (cap N))).subset
    fun x hx => QGCT.Prefix.includes _ _ hx.1
  obtain ⟨g,hg,hg'⟩ := hs.mem_P (enc := encBits)
  obtain ⟨f,hf,hf'⟩ := simple_poly
  let t := fun x => if screen x then f x else g (canonicalCore x)
  have ht : Legal t := screen_poly.ite' hf (hg.comp core_poly)
  refine ⟨{x | t x},⟨t,ht,fun _ => Iff.rfl⟩,?_⟩
  intro x hx
  change t x = true ↔ _
  by_cases he : screen x = true
  · rw [show t x = f x from ite_eq_left he,← hf']
    exact screen_extends x he
  have hh : (canonicalCore x).length ≤ cap N := by
    simpa [protectedRow,he] using hx
  rw [show t x = g (canonicalCore x) from ite_eq_right he,← hg']
  exact (and_iff_right hh).trans (core_sat x)

def witness (N : ℕ) := preserve (protected_poly N) (max 100 N)

theorem witness_poly (N : ℕ) : (witness N).language ∈ Cslib.Complexity.P encBits :=
  (preserve_poly ..).mpr (extends_protected N)

theorem extra_guard (h : QGCT.Catalog.Split.Singletons (cnfDecoder.decode x)) :
    guard x = true := by
  apply regular_guard
  intro C hc
  apply pairwise_clear
  intro a ha b hb _ _
  exact Or.inl (h C hc a ha b hb)

theorem protected_iff (N : ℕ) (x : Word) :
    cover (protectedRow N) (max 100 N) x = true ↔ protectedRow N x = true := by
  rw [cover_iff]
  refine ⟨?_,Or.inl⟩
  rintro (h|h|h)
  · exact h
  · simp [protectedRow,cap_covers h]
  · simp [protectedRow,screen,extra_guard h]

theorem witness_iff (N : ℕ) (x : Word) :
    x ∈ (witness N).language ↔ (protectedRow N x = true → x ∈ sat.language) := by
  rw [witness,preserve,adjusted_mem sat_length,protected_iff]

theorem witness_leaves (N : ℕ) : Leaves (witness N).language := by
  intro x hx
  have hg : guard x = true := by
    apply regular_guard
    intro C hc
    have h := hx C hc
    match C with
    | [] | [_] => exact pairwise_clear (by simp [Pairwise])
    | _::_::_ => simp at h
  change x ∈ (witness N).language ↔ x ∈ sat.language
  rw [witness_iff]
  simp [protectedRow,screen,hg]

theorem witness_stable (N : ℕ) : Stable (witness N).language 0 := by
  intro x _ z
  have hc : canonicalCore (prepend z x) = canonicalCore x := by
    simp [canonicalCore,parse_prepend,reduce,taut]
  have he : emptyClause (prepend z x) = emptyClause x := by
    apply Bool.eq_iff_iff.mpr
    rw [emptyClause_iff,emptyClause_iff]
    change [] ∈ formula (prepend z x) ↔ [] ∈ formula x
    simp [parse_prepend]
  have hp : protectedRow N (prepend z x) = protectedRow N x := by
    simp [protectedRow,hc,screen,guard,parse_prepend,clear_head,he]
  change prepend z x ∈ (witness N).language ↔ x ∈ (witness N).language
  rw [witness_iff,witness_iff,hp,sat_prepend]

theorem core_length (l : ℕ) (i : Name d) :
    8*d+19 ≤ (canonicalCore (encCNF (forbidden l i))).length := by
  have ht : reduce (atom (number i) true) = atom (number i) true := by
    simp [reduce,atom,taut]
  rw [canonicalCore,decode,forbidden,reduce,List.filter_append]
  change _ ≤ (encCNF (_ ++ reduce (atom (number i) true))).length
  rw [ht,concat,List.length_append,atom_length,number_length]
  omega

theorem witness_wrong (hd : cap N ≤ d) (l : ℕ) (i : Name d) :
    encCNF (forbidden l i) ∈ (witness N).language ∧
      encCNF (forbidden l i) ∉ sat.language := by
  have h : ¬(canonicalCore (encCNF (forbidden l i))).length ≤ cap N := by
    have := core_length l i
    omega
  refine ⟨(witness_iff N _).mpr ?_,forbidden_sat l i⟩
  simp [protectedRow,(forbidden_not_covered l i).1,h]

theorem witness_error_four (N : ℕ) :
    ∃ x, Duplicate.clauses x = 4 ∧ ¬QGCT.Deletion.Right (witness N).language x := by
  let i : Name (cap N) := ⟨0,Nat.two_pow_pos _⟩
  let x := encCNF (forbidden 0 i)
  have hw := witness_wrong (N := N) le_rfl 0 i
  have he : ¬QGCT.Deletion.Right (witness N).language x := fun h => hw.2 (h.mp hw.1)
  have hn : Duplicate.clauses x = 4 := by
    unfold x
    rw [Duplicate.clauses,decode,forbidden,List.length_append,List.length_append]
    rfl
  exact ⟨x,hn,he⟩

theorem witness_rich (N r c : ℕ) (hc : r+6 ≤ c) : Rich (witness N).language c r := by
  obtain ⟨x,hn,he⟩ := witness_error_four N
  exact tail_of_error (witness_stable N) (witness_leaves N) (Nat.zero_le _) he r c (by omega)

theorem witness_many (N : ℕ) : ∀ᶠ n in atTop, Exceptions (witness N) n := by
  filter_upwards [eventually_ge_atTop ((encCNF missing).length+639+8*cap N)] with n hn
  let l := n-((encCNF missing).length+(8*deficit n+19))
  have hl : 620 ≤ l := by unfold l deficit; omega
  have hd : cap N ≤ deficit n := by unfold deficit; omega
  refine ⟨fun i => encCNF (forbidden l i),?_,fun i =>
    ⟨?_,⟨_,rfl⟩,witness_wrong hd l i⟩⟩
  · intro i j h
    apply number_inj
    have he := encCNF.injective h
    simp only [forbidden,List.append_cancel_left_eq,atom,List.cons.injEq,Prod.mk.injEq] at he
    exact he.1.1.1
  rw [forbidden_length hl]
  unfold l deficit
  omega

theorem witness_keeps (N : ℕ) : Keeps screen N (witness N) := by
  have hk := preserved (protected_poly N) N
  exact ⟨hk.length,fun x hx => hk.promise x (by simp [protectedRow,hx]),hk.single,
    hk.first,hk.pairs,hk.orbit⟩

theorem witness_error (N n : ℕ) : error (witness N) n ≤ error (model N) n := by
  apply QGCT.Deletion.density_mono
  intro x hx
  obtain ⟨w,hw⟩ := hx
  by_cases he : protectedRow N x = true
  · exact False.elim (hw ((preserved (protected_poly N) N).promise x he w))
  have hc : screen x = false := by
    rw [protectedRow,Bool.or_eq_true,not_or] at he
    exact Bool.eq_false_iff.mpr he.1
  refine ⟨w,?_⟩
  simp only [witness,model,preserve,adjust_check,change,cover,Bool.eq_false_iff.mpr he,hc] at hw ⊢
  exact hw

theorem witness_loss (N : ℕ) {w : ℕ → ℝ} (hw : Integrable w) :
    Summable (fun n => w n * error (witness N) n) ∧
      loss w (witness N) ≤ loss w (model N) := by
  have hh (n : ℕ) := mul_le_mul_of_nonneg_left (witness_error N n) (hw.1 n)
  have hs : Summable (fun n => w n * error (witness N) n) :=
    .of_nonneg_of_le (fun n => mul_nonneg (hw.1 n) (density_nonneg _ _)) hh (loss_summable hw N)
  exact ⟨hs,Summable.tsum_le_tsum hh hs (loss_summable hw N)⟩

theorem length_enc_perm {φ ψ : CNF ℕ} (h : φ.Perm ψ) :
    (encCNF φ).length = (encCNF ψ).length := by
  induction h with
  | nil => rfl
  | cons a h ih => rw [clause_cons,clause_cons,List.length_append,List.length_append,ih]
  | swap => simp only [clause_cons,List.length_append]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem guard_reduce (x : Word) : guard x = true ↔ Regular (reduce (formula x)) := by
  rw [guard,List.all_eq_true]
  constructor
  · intro h C hc
    exact h C (List.mem_filter.mp hc).1
  intro h C hc
  by_cases ht : taut C = true
  · simp [clear,ht]
  exact h C (List.mem_filter.mpr ⟨hc,by simp [ht]⟩)

theorem screen_reduce (x : Word) :
    screen x = true ↔ Regular (reduce (formula x)) ∨ [] ∈ reduce (formula x) := by
  rw [screen,Bool.or_eq_true,guard_reduce,emptyClause_iff]
  refine or_congr Iff.rfl ?_
  change [] ∈ formula x ↔ _
  simp [reduce,taut]

/-- The accepted set depends only on the multiset of nontautological
clauses, independently of spelling, order or added tautologies. -/
theorem witness_permutation (N : ℕ) (h : (reduce (formula x)).Perm (reduce (formula y))) :
    x ∈ (witness N).language ↔ y ∈ (witness N).language := by
  have hp : screen x = true ↔ screen y = true := by
    rw [screen_reduce,screen_reduce]
    simp only [Regular,h.mem_iff]
  have hsat : x ∈ sat.language ↔ y ∈ sat.language := by
    rw [semantics,semantics]
    apply exists_congr
    intro τ
    rw [← reduced_eval _ τ,← reduced_eval (formula y) τ]
    simp only [CNF.eval_eq_true_iff,h.mem_iff]
  rw [witness_iff,witness_iff]
  have he : (canonicalCore x).length = (canonicalCore y).length := length_enc_perm h
  have hs : screen x = screen y := Bool.eq_iff_iff.mpr hp
  rw [protectedRow,protectedRow,he,hs,hsat]

theorem witness_prefix (N : ℕ) {m : ℕ} (hm : m ≤ N) :
    QGCT.Prefix.cutoff (witness N) m = QGCT.Prefix.cutoff sat m :=
  PrefixGeometry.same_prefix_cutoff (witness_keeps N).length sat_length
    (fun x w hx _ => (witness_keeps N).first x (hx.trans hm) w)

theorem evidence (N B L : ℕ) (hL : N ≤ L) {w : ℕ → ℝ} (hw : Integrable w)
    {ε : ℝ} (hε : loss w (model L) < ε) :
    ∃ i, Evidence N B w ε (witness L) i := by
  obtain ⟨i,hi,he⟩ := exists_setOf_pIndexed_eq (witness_poly L) B
  have hm : ∀ m, Matches (witness L) m i := (fixed_index _ _).mpr he
  have hk := witness_keeps L
  obtain ⟨hs,hb⟩ := witness_loss L hw
  refine ⟨i,hi,hm,(PrefixGeometry.Orientation.bounded_iff _).mpr (witness_poly L),
    fun _ h => witness_prefix L (h.trans hL),fun m => prefix_le (hm m),
    ⟨hk.length,hk.promise,hk.single,fun x hx => hk.first x (hx.trans hL),hk.pairs,hk.orbit⟩,
    fun x hx => (witness_iff ..).mpr (fun _ => hx),
    fun n => (witness_error L n).trans (error_bound L n),hs,hb.trans_lt hε,witness_many L,?_⟩
  intro d r b z hr hd l m j j'
  let x := raw (encCNF (units (rangeNames b r) z)) l m j j'
  have hx : screen x = true := by simp [screen,x,raw_guard]
  exact (hm x.length x le_rfl).trans
    ((fixed_extends sat_length hk.length hk.promise x hx).trans (raw_sat hr hd _ _ _ _))

def CoreInvariant (F : Set Word) :=
  ∀ x y : Word, reduce (formula x) = reduce (formula y) → (x ∈ F ↔ y ∈ F)

theorem CoreInvariant.stable (h : CoreInvariant F) : Stable F 0 := by
  intro x _ z
  apply h
  simp [parse_prepend,reduce,taut]

theorem witness_core (N : ℕ) : CoreInvariant (witness N).language :=
  fun _ _ h => witness_permutation N (List.Perm.of_eq h)

/-- There is a single clocked program, with all the previous replay
guarantees, for which the normalized detection sum diverges on each
layer c ≥ r+6. The same program works simultaneously for every r. -/
theorem joint (N B : ℕ) {w : ℕ → ℝ} (hw : Integrable w) {ε : ℝ} (hε : 0 < ε) :
    ∃ L i, Evidence N B w ε (witness L) i ∧
      (∀ C ≤ B, ∀ M (K : Type*) [Field K],
        (branchGrid (witness L) C M K).rank = (branchGrid sat C M K).rank) ∧
      CoreInvariant (QGCT.Uniform.Search.base i) ∧ Leaves (QGCT.Uniform.Search.base i) ∧
      ∀ r c, r+6 ≤ c → Rich (QGCT.Uniform.Search.base i) c r := by
  obtain ⟨M,hM⟩ := finite_prefix B
  obtain ⟨L,hL,hN⟩ := (((loss_tends_to_zero hw).eventually_lt_const hε).and
    (eventually_ge_atTop (max M N))).exists
  obtain ⟨i,hi⟩ := evidence N B L ((le_max_right ..).trans hN) hw hL
  refine ⟨L,i,hi,hM (witness L) sat (witness_prefix L (Nat.zero_le _)) ?_,?_⟩
  · intro x hx
    rw [Description.accepts,Description.accepts,(witness_keeps L).length,sat_length]
    simp only [(witness_keeps L).first x (hx.trans ((le_max_left ..).trans hN))]
  rw [(fixed_index _ _).mp hi.single]
  exact ⟨witness_core L,witness_leaves L,witness_rich L⟩

/-! ## Filling both parities under invariance of the decoded core -/

def finalMark (b : Bool) := QGCT.First.tag (head []) ++ if b then [false] else []

def finish (x : Word) (b : Bool) := encCNF (formula x) ++ finalMark b

theorem mark_read (b : Bool) : formula (finalMark b) = [[(0,true),(0,false)]] := by
  have hn : head [] ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [head,List.length_append,token_length,List.length_nil] at this
    omega
  have ha : finalMark b ≠ [] := by simp [finalMark,tag_ne hn]
  rw [parse,frames_of_ne_nil ha,finalMark,(tag_suffix ..).1,(tag_suffix ..).2]
  have hb : clause (head []) = [(0,true),(0,false)] := by
    simp only [head,token,clause,frames_delimit_append,List.map_cons,frames_nil,List.map_nil]
    rfl
  cases b <;> simp [hb]

theorem finish_read (x : Word) (b : Bool) :
    formula (finish x b) = formula x ++ [[(0,true),(0,false)]] := by
  rw [finish,QGCT.Relay.read_prefix,mark_read]

theorem finish_length (x : Word) (b : Bool) :
    (finish x b).length = (finish x false).length + if b then 1 else 0 := by
  cases b <;> simp [finish,finalMark,add_assoc]

theorem finish_split (h : QGCT.Deletion.Split x y z) (b : Bool) :
    QGCT.Deletion.Split (finish x b) (finish y b) (finish z b) := by
  obtain ⟨_,_,P,Q,a,r,C,hx,hy,hz⟩ := h
  have hs := QGCT.Consistency.canonical P Q a r C
  refine ⟨?_,?_,P,Q ++ [[(0,true),(0,false)]],a,r,C,?_,?_,?_⟩
  · rw [finish,finish,hx,hy]
    exact hs.1.after _
  · rw [finish,finish,hx,hz]
    exact hs.2.1.after _
  · simp [finish_read,hx,List.append_assoc]
  · simp [finish_read,hy,List.append_assoc]
  · simp [finish_read,hz,List.append_assoc]

theorem CoreInvariant.finished (h : CoreInvariant F) (x : Word) (b : Bool) :
    finish x b ∈ F ↔ x ∈ F := by
  apply h
  simp [finish_read,reduce,taut]

theorem with_mark (hp : CoreInvariant F) (hx : x ∈ failures F 0 c p) (b : Bool) :
    finish x b ∈ failures F 0 (c+1) ((finish x false).length + if b then 1 else 0) := by
  obtain ⟨_,⟨hc,_⟩,y,z,hs,_,_,he⟩ := mem_failures.mp hx
  refine mem_failures.mpr ⟨finish_length x b,?_,⟨finish y b,finish z b,finish_split hs b,
    Nat.zero_le _,Nat.zero_le _,?_⟩⟩
  · have ht : (formula x).length = c := hc
    rw [Active,Duplicate.clauses,Duplicate.slots,finish_read,List.length_append,ht,CNF.length_vars]
    simp
  · rwa [hp.finished,hp.finished,hp.finished]

theorem both_parities (hp : CoreInvariant F) (hx : x ∈ failures F 0 c p) (k : ℕ) :
    ∃ a : ℕ, ∀ (b : Bool) (d : ℕ), (d+k).choose k * 2^d ≤
      (layer F (c+1+(k+1)) (a+(if b then 1 else 0)+2*d)).card := by
  refine ⟨(finish x false).length+(k+1)*width,?_⟩
  intro b d
  rw [add_right_comm (finish x false).length ((k+1)*width)]
  exact many hp.stable (with_mark hp hx b) k d

theorem interlace {f : ℕ → ℝ} (p : ℕ)
    (h : ∀ b : Bool, Tendsto (fun d => f (p+(if b then 1 else 0)+2*d)) atTop atTop) :
    Tendsto f atTop atTop := by
  apply tendsto_atTop.mpr
  intro a
  obtain ⟨k,hk⟩ := eventually_atTop.mp ((tendsto_atTop.mp (h false) a).and
    (tendsto_atTop.mp (h true) a))
  filter_upwards [eventually_ge_atTop (p+2*k)] with n hn
  obtain ⟨he,ho⟩ := hk ((n-p)/2) (by omega)
  by_cases hh : n = p+2*((n-p)/2)
  · exact (show a ≤ f (p+2*((n-p)/2)) from he).trans_eq (congrArg f hh.symm)
  exact (show a ≤ f (p+1+2*((n-p)/2)) from ho).trans_eq (congrArg f (by omega))

/-- Full growth at every sufficiently large raw length, on *each*
fixed layer sufficiently far above the erroneous formula. -/
theorem full_growth (hp : CoreInvariant F) (hf : Leaves F)
    (hw : ¬QGCT.Deletion.Right F x) {r : ℕ} (hc : Duplicate.clauses x+r+3 ≤ c)
    {q : ℝ} (hq : 0 ≤ q) (h : 1 ≤ 2*q^2) : Tendsto (mass F c r q) atTop atTop := by
  obtain ⟨p,_,y,hy⟩ := (Duplicate.burst (wrong_active hf hw) hw).nonempty 0
  have hd := mem_layer.mp hy
  have ht : y ∈ failures F 0 (Duplicate.clauses x) p :=
    mem_filter.mpr ⟨hy,conflict_of_detect hd.2.2 hd.2.1 (Nat.zero_le _) hf⟩
  let k := c-Duplicate.clauses x-2
  have hk : r < k := by unfold k; omega
  obtain ⟨a,ha⟩ := both_parities hp ht k
  have he : Duplicate.clauses x+1+(k+1) = c := by unfold k; omega
  rw [he] at ha
  exact interlace a (fun b => line_growth hk (ha b) hq h)

theorem all_lengths (N r c : ℕ) (hc : r+7 ≤ c) {q : ℝ}
    (hq : 0 ≤ q) (h : 1 ≤ 2*q^2) :
    Tendsto (mass (witness N).language c r q) atTop atTop := by
  obtain ⟨x,hn,he⟩ := witness_error_four N
  exact full_growth (witness_core N) (witness_leaves N) he (by omega) hq h

/-- A single frequently bounded normalized count excludes errors up to
an explicit clause threshold, with no restriction on the raw length. -/
theorem sparse_recovery (hp : CoreInvariant F) (hf : Leaves F)
    {r : ℕ} (hc : Duplicate.clauses x+r+3 ≤ c)
    {q : ℝ} (hq : 0 ≤ q) (h : 1 ≤ 2*q^2) {A : ℝ}
    (ht : ∃ᶠ n : ℕ in atTop, mass F c r q n ≤ A) : QGCT.Deletion.Right F x := by
  by_contra hw
  exact ht ((full_growth hp hf hw hc hq h).eventually (eventually_gt_atTop A) |>.mono
    (fun _ ha => ha.not_ge))

end Detection
end QGCT.Cycles.CloudGeometry.Suffix.Cut.Layout.Replay
