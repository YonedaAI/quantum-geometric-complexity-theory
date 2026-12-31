module

public import QGCT.Consistency.MaskProfiles
public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-!
# Disjoint renamings of exact-three formulas

Reserve an interval of 2^m identifiers for each index i. Every literal
has the same name length. Deletions can never introduce a name from a
different interval. All polls use one given candidate on canonical
renamings of the same formula.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Bands

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix QGCT.Deletion

variable {d p q m n b k j : ℕ} {F G : Set Word} {x y z : Word}

open Cslib.Complexity.UniformDiagonalization Width Anchor

variable {L i j' r t c : ℕ} {φ ψ ρ A B : Formula} {u v w : Term} {C D : Clause ℕ}


def span (L : ℕ) (φ : Formula) := (encCNF φ).length + L

def start (m i : ℕ) := 2^(2*m) + 2^m*i

def nameAt (m i v : ℕ) := start m i + v

def Owns (m i v : ℕ) := start m i ≤ v ∧ v < start m (i+1)

def N (m : ℕ) := 2*m+1

def Ceiling (m : ℕ) := m * (3*delta (N m)+1)

def renamed (L : ℕ) (φ : Formula) (i : ℕ) := φ.relabel (nameAt (span L φ) i)

theorem owner {a : ℕ} (hi : Owns m i a) (hj : Owns m j a) : i = j := by
  have up : Monotone (start m) := fun _ _ h => Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _
  rcases lt_trichotomy i j with h|h|h
  · exact (hi.2.not_ge ((up h).trans hj.1)).elim
  · exact h
  exact (hj.2.not_ge ((up h).trans hi.1)).elim

theorem owned (i : ℕ) {a : ℕ} (ha : a < 2^m) : Owns m i (nameAt m i a) := by
  unfold Owns nameAt start
  rw [Nat.mul_succ]
  omega

theorem right_width (hi : i < 2^m) {a : ℕ} (ha : a < 2^m) :
    (encNat (nameAt m i a)).length = N m := by
  have hz : 2^m*i+a < 2^(2*m) := by
    rw [two_mul,pow_add]
    have h := Nat.mul_le_mul_left (2^m) hi
    rw [Nat.mul_succ] at h
    omega
  rw [nameAt,start,Nat.add_assoc]
  exact Catalog.Split.number_length (d := 2*m) ⟨_,hz⟩

theorem in_range (L : ℕ) (hc : C ∈ φ) (ha : u ∈ C) : u.1 < 2^span L φ := by
  apply Nat.size_le.mp
  rw [← Nat.size_eq_bits_len]
  exact (name_bound hc ha).trans (Nat.le_add_right _ _)

theorem same (L : ℕ) (φ : Formula) (i : ℕ) :
    encCNF (renamed L φ i) ∈ Prefix.sat.language ↔ φ.Satisfiable := by
  rw [semantics,decode]
  exact CNF.satisfiable_relabel (fun _ _ he => Nat.add_left_cancel he) _

def Uses (m i : ℕ) (φ : Formula) := ∀ C ∈ φ, ∀ a ∈ C, Owns m i a.1

theorem regular (h : φ.IsExactThreeDistinct) (hi : i < 2^span L φ) :
    Regular (N (span L φ)) 3 (renamed L φ i) ∧ Uses (span L φ) i (renamed L φ i) := by
  have hinj : Function.Injective (nameAt (span L φ) i) := fun _ _ he => Nat.add_left_cancel he
  constructor
  · intro D hd
    obtain ⟨C,hc,rfl⟩ := List.mem_map.mp hd
    obtain ⟨hl,hn⟩ := h _ hc
    refine ⟨by simpa [Clause.relabel] using hl,?_,?_⟩
    · simpa only [Clause.relabel,List.map_map,Function.comp_def,Prod.map_fst] using hn.map hinj
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact right_width hi (in_range _ hc hb)
  intro D hd a ha
  obtain ⟨C,hc,rfl⟩ := List.mem_map.mp hd
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact owned _ (in_range _ hc hb)

theorem Uses.erase (h : Uses m i (A ++ C::B)) (hd : D.Sublist C) : Uses m i (A ++ D::B) := by
  intro E he a ha
  rcases List.mem_append.mp he with hh|hh
  · exact h _ (List.mem_append_left _ hh) _ ha
  rcases List.mem_cons.mp hh with rfl|hh
  · exact h C (by simp) _ (hd.subset ha)
  exact h E (List.mem_append_right _ (List.mem_cons_of_mem _ hh)) _ ha

theorem Uses.lookup (h : Uses m i φ) {a : ℕ} (ha : a ∈ φ.vars) : Owns m i a := by
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
  obtain ⟨C,hc,hv⟩ := List.mem_flatten.mp ht
  exact h _ hc _ hv

theorem clause_size (h : Aligned n C) :
    (delimit (code C)).length = C.length * delta n + 1 := by
  induction C with
  | nil => rw [List.length_nil,Nat.zero_mul]; rfl
  | cons u C ih =>
    rw [cons_delimit,List.length_append,unitWord_length,h u List.mem_cons_self,
      ih (fun a ha => h a (List.mem_cons_of_mem _ ha)),List.length_cons,Nat.succ_mul]
    omega

theorem triple_size (h : Regular n 3 φ) :
    (encCNF φ).length = φ.length * (3*delta n + 1) := by
  induction φ with
  | nil => rw [List.length_nil,Nat.zero_mul]; rfl
  | cons C φ ih =>
    obtain ⟨hl,_,ha⟩ := h _ List.mem_cons_self
    rw [clause_cons,List.length_append,clause_size ha,hl,
      ih (fun D hD => h D (List.mem_cons_of_mem _ hD)),List.length_cons,Nat.succ_mul φ.length]
    omega

theorem count_bound (L : ℕ) (φ : Formula) : φ.length ≤ span L φ := by
  have hh := Prefix.parts (encCNF φ)
  have he : (frames (encCNF φ)).length = φ.length := by
    simpa only [List.length_map] using congrArg List.length ((parse _).symm.trans (decode φ))
  exact he ▸ (hh.trans (Nat.le_add_right _ L))

theorem fits (h : φ.IsExactThreeDistinct) (hi : i < 2^span L φ) :
    (encCNF (renamed L φ i)).length ≤ Ceiling (span L φ) := by
  rw [triple_size (regular h hi).1,renamed,CNF.relabel,List.length_map,Ceiling]
  exact Nat.mul_le_mul_right _ (count_bound _ _)


open ComputableInPolyTime Filter

def classes (m : ℕ) := 16*(Ceiling m+1)^2

def quota (d m : ℕ) := classes m * (Ceiling m+1)^d

theorem quota_small (d : ℕ) : ∀ᶠ m in atTop, 2*quota d m+1 < 2^m := by
  apply PolynomiallyBounded.eventually_lt_two_pow (f:=fun m => 2*quota d m+1)
  unfold quota classes Ceiling delta N
  fun_prop

theorem quota_time (d : ℕ) : ComputableInPolyTime (quota d) encUnary encUnary := by
  have hw : ComputableInPolyTime (fun m => Ceiling m+1) encUnary encUnary := by
    unfold Ceiling delta N
    fun_prop
  exact unary_mul' (unary_mul' (const 16) ((unary_pow 2).comp hw)) ((unary_pow d).comp hw)

theorem span_time (L : ℕ) : ComputableInPolyTime (span L) encCNF encUnary :=
  unary_add' (length_bits_comp (encoding_comp id')) (const L)

theorem word_time (L : ℕ) :
    ComputableInPolyTime (fun p : Formula × ℕ => encCNF (renamed L p.1 p.2))
      (encProd encCNF encUnary) encBits := by
  have hs := (span_time L).comp ((fst encCNF encUnary).comp (fst _ encNat))
  have hu : ComputableInPolyTime
      (fun p : (Formula × ℕ) × ℕ => nameAt (span L p.1.1) p.1.2 p.2)
      (encProd (encProd encCNF encUnary) encNat) encNat :=
    binary_add' (binary_add' (binary_two_pow.comp (unary_mul' (const 2) hs))
      (binary_mul' (binary_two_pow.comp hs) (unary_to_binary.comp
        ((snd encCNF encUnary).comp (fst _ _))))) (snd _ _)
  have ht : ComputableInPolyTime (fun p : Formula × ℕ => renamed L p.1 p.2)
      (encProd encCNF encUnary) encCNF :=
    CNF.computableInPolyTime_relabelWithInput
      (α:=Formula × ℕ) (encIn:=encProd encCNF encUnary)
      (f:=fun p => nameAt (span L p.1) p.2) (φ:=Prod.fst)
      (encV:=encNat) (encW:=encNat) (fst _ _) hu
  exact ht.encoding_comp

variable {f : Word → Bool}

def votes (f : Word → Bool) (L d : ℕ) (φ : Formula) :=
  let q := quota d (span L φ)
  decide (q < (List.range (2*q+1)).countP fun i => f (encCNF (renamed L φ i)))

theorem votes_time (hf : ComputableInPolyTime f encBits encBool) (L d : ℕ) :
    ComputableInPolyTime (votes f L d) encCNF encBool := by
  have hn := (quota_time d).comp (span_time L)
  have hs := unary_add' (unary_mul' (const 2) hn) (const 1)
  exact unary_lt' hn (countPWith (hf.comp (word_time L)) id' (ComputableInPolyTime.range.comp hs))

theorem obstacle (hg : YonedaAI.UniformGoal) {g : Formula → Bool}
    (hp : ComputableInPolyTime g encCNF encBool) :
    ∃ φ : Formula, φ ≠ [] ∧ φ.IsExactThreeDistinct ∧ ¬(g φ = true ↔ φ.Satisfiable) := by
  by_contra! he
  have ha : EUThreeSAT ∈ P encCNF := by
    have hn : ComputableInPolyTime (fun φ : Formula => decide (0 < φ.length)) encCNF encBool :=
      unary_lt' (const _) (length_list (encClause encNat))
    refine ⟨_,EUThreeSAT.computableInPolyTime_syntaxCheck.bool_and' (hn.ite hp (const true)),?_⟩
    intro φ
    rw [Bool.and_eq_true_iff,EUThreeSAT.syntaxCheck_iff]
    change φ.IsExactThreeDistinct ∧ φ.Satisfiable ↔ _
    apply and_congr_right
    intro h
    by_cases hv : φ = []
    · subst φ
      exact iff_of_true ⟨fun _ => true,rfl⟩ rfl
    have hx := List.length_pos_iff.mpr hv
    simpa [hx] using (he _ hv h).symm
  exact hg (EUThreeSAT_npComplete.P_eq_NP_of_mem_P ha encBits)


theorem many {f : Word → Bool} (he : ∀ x : Word, x ∈ F ↔ f x = true)
    (hw : ¬(votes f L d φ = true ↔ φ.Satisfiable)) :
    ∃ T : Finset ℕ, quota d (span L φ) < T.card ∧
      ∀ i ∈ T, i < 2*quota d (span L φ)+1 ∧ ¬Right F (encCNF (renamed L φ i)) := by
  let q := quota d (span L φ)
  let p (i : ℕ) := f (encCNF (renamed L φ i))
  let S := (Finset.range (2*q+1)).filter fun i => p i = true
  have hs : ((List.range (2*q+1)).filter p).toFinset = S := by ext; simp [S]
  have hv : votes f L d φ = true ↔ q < S.card := by
    change decide (q < (List.range (2*q+1)).countP p) = true ↔ _
    rw [decide_eq_true_eq,List.countP_eq_length_filter,←hs,
      List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  by_cases h : φ.Satisfiable
  · have hn : S.card ≤ q := Nat.le_of_not_lt fun hh => hw (iff_of_true (hv.mpr hh) h)
    let T := (Finset.range (2*q+1)).filter fun i => ¬p i = true
    have ht : S.card + T.card = 2*q+1 :=
      (card_filter_add_card_filter_not (s:=Finset.range (2*q+1))
        (fun i => p i = true)).trans (card_range _)
    refine ⟨T,show q < T.card by omega,fun i hi => ?_⟩
    obtain ⟨hm,hp⟩ := mem_filter.mp hi
    exact ⟨mem_range.mp hm,fun hr => hp ((he _).mp (hr.mpr ((same _ _ _).mpr h)))⟩
  have hn : q < S.card := hv.mp (of_not_not fun hn => hw (iff_of_false hn h))
  refine ⟨S,hn,fun i hi => ?_⟩
  obtain ⟨hm,hp⟩ := mem_filter.mp hi
  exact ⟨mem_range.mp hm,fun hr => h ((same _ _ _).mp (hr.mp ((he _).mpr hp)))⟩

structure Source (F : Set Word) (d L : ℕ) (φ : Formula) (T : Finset ℕ) : Prop where
  proper : φ ≠ []
  valid : φ.IsExactThreeDistinct
  numerous : quota d (span L φ) < T.card
  rows : ∀ i ∈ T, i < 2^span L φ ∧ ¬Right F (encCNF (renamed L φ i))

theorem source (hg : YonedaAI.UniformGoal) (hp : F ∈ P encBits) (d n : ℕ) :
    ∃ L > n, ∃ φ T, Source F d L φ T := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (quota_small d)
  let L := M+n+1
  obtain ⟨f,hf,he⟩ := mem_P.mp hp
  obtain ⟨φ,hn,hv,hw⟩ := obstacle hg (votes_time hf L d)
  obtain ⟨T,ht,hr⟩ := many he hw
  have hh : M ≤ span L φ := by unfold L span; omega
  exact ⟨L,by omega,φ,T,hn,hv,ht,fun i hi =>
    ⟨(hr i hi).1.trans (hM _ hh),(hr i hi).2⟩⟩

end QGCT.Consistency.Bands