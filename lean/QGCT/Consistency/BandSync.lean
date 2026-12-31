module

public import QGCT.Consistency.BandDescent

/-!
# A synchronized family of disjoint failures for every listed program

Across one family, all roots are renamings of one exact-three formula.
The failed parents have one bit length and one clause count. Every
address has the same three report bits. A nonterminal family has a
single pair of adjacent deletion intervals, with correct and distinct
children. Observations from different addresses use disjoint sets of
variables, including the children.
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


abbrev Class := ℕ × ℕ × Bool × Bool × Bool × Bool

def signature (F : Set Word) (p : ℕ) (branch : Bool) (x y z : Word) : Class :=
  (x.length,p,branch,decide (x ∈ F),decide (y ∈ F),decide (z ∈ F))

def gallery (m : ℕ) : Finset Class :=
  (range (Ceiling m+1)) ×ˢ (range (Ceiling m+1)) ×ˢ univ

theorem gallery_card (m : ℕ) : (gallery m).card = classes m := by
  simp [gallery,classes,Fintype.card_prod]
  ring

theorem Fault.signature_mem {branch : Bool} (h : Fault F m c i p branch x y z)
    (hx : x.length ≤ Ceiling m) : signature F p branch x y z ∈ gallery m := by
  simp only [signature,gallery,mem_product,mem_range,Nat.lt_succ_iff,mem_univ,and_true]
  exact ⟨hx,h.offset.trans hx⟩

structure Matches (F : Set Word) (m c i n p : ℕ) (branch a b e : Bool) (x y z : Word) : Prop where
  failure : Fault F m c i p branch x y z
  length : x.length = n
  reports : (x ∈ F ↔ a = true) ∧ (y ∈ F ↔ b = true) ∧ (z ∈ F ↔ e = true)

variable {branch a b' e : Bool}

variable {T S : Finset ℕ}

structure Group (F : Set Word) (n d L : ℕ) (φ : Formula) (T : Finset ℕ)
    (p : ℕ) (branch a b e : Bool) (X Y Z : ℕ → Word) : Prop where
  proper : φ ≠ []
  exact_three : φ.IsExactThreeDistinct
  bounds : N (span L φ) ≤ n ∧ n ≤ Ceiling (span L φ)
  many : (n+1)^d < T.card
  roots : ∀ i ∈ T, i < 2^span L φ ∧ ¬Right F (encCNF (renamed L φ i))
  synchronized : ∀ i ∈ T, Matches F (span L φ) φ.length i n p branch a b e (X i) (Y i) (Z i)

def Pack (F : Set Word) (d t : ℕ) :=
  ∃ L > t, ∃ φ T n p branch a b e X Y Z, Group F n d L φ T p branch a b e X Y Z

theorem Source.pick (H : Source F d L φ T) (hi : i ∈ T) :
    ∃ p branch x y z, x.length ≤ Ceiling (span L φ) ∧
      Fault F (span L φ) φ.length i p branch x y z := by
  obtain ⟨hw,he⟩ := H.rows _ hi
  obtain ⟨hr,hu⟩ := regular H.valid hw
  obtain ⟨p,b,x,y,z,hx,hf⟩ := descend_owned (List.length_pos_iff.mpr H.proper)
    (by simp [renamed,CNF.relabel]) (Body.regular hr) hu he
  exact ⟨_,_,_,_,_,hx.trans (fits H.valid hw),hf⟩

theorem Source.synchronize (H : Source F d L φ T) (hl : t < L) : Pack F d t := by
  choose! P B X Y Z h using fun i hi => H.pick (i:=i) hi
  let m := span L φ
  let g (i : ℕ) := signature F (P i) (B i) (X i) (Y i) (Z i)
  have hh (i : ℕ) (hi : i ∈ T) : g i ∈ gallery m :=
    (h i hi).2.signature_mem (h i hi).1
  have hb : (gallery m).card * (Ceiling m+1)^d < T.card := by
    rw [gallery_card]; exact H.numerous
  obtain ⟨⟨n,p,r,a,b,e⟩,_,hq⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hh hb
  let S := T.filter fun i => g i = (n,p,r,a,b,e)
  have hs : (Ceiling m+1)^d < S.card := hq
  have hx (i : ℕ) (hi : i ∈ S) :
      Matches F m φ.length i n p r a b e (X i) (Y i) (Z i) := by
    obtain ⟨ht,he⟩ := mem_filter.mp hi
    change signature F _ _ _ _ _ = _ at he
    simp only [signature,Prod.mk.injEq] at he
    obtain ⟨hn,hp,hr,ha,hb,he⟩ := he
    refine ⟨hp ▸ hr ▸ (h i ht).2,hn,?_⟩
    rw [←ha,←hb,←he]
    simp
  obtain ⟨i,hi⟩ := card_pos.mp ((Nat.zero_le _).trans_lt hs)
  have hlen := (hx i hi).length
  have hn := hlen.symm.trans_le (h i (mem_filter.mp hi).1).1
  exact ⟨L,hl,φ,S,n,p,r,a,b,e,X,Y,Z,H.proper,H.valid,
    ⟨(hx i hi).failure.parent.large.trans_eq hlen,hn⟩,
    (Nat.pow_le_pow_left (Nat.succ_le_succ hn) d).trans_lt hs,
    fun i hi => H.rows i (mem_filter.mp hi).1,hx⟩

theorem packed (hg : YonedaAI.UniformGoal) (hp : F ∈ P encBits) (d t : ℕ) : Pack F d t := by
  obtain ⟨L,hL,φ,T,H⟩ := source hg hp d t
  exact H.synchronize hL

theorem indexed_iff : YonedaAI.UniformGoal ↔ ∀ i d t, Pack (Uniform.Search.base i) d t := by
  refine ⟨fun hg i => packed hg (Uniform.Search.base_poly i),?_⟩
  intro h
  rw [uniform_sat]
  intro hp
  obtain ⟨i,hi⟩ := Uniform.Search.exhaustive hp
  obtain ⟨L,_,φ,T,n,p,r,a,b,e,X,Y,Z,H⟩ := h i 0 0
  obtain ⟨j,hj⟩ := card_pos.mp ((Nat.zero_le _).trans_lt H.many)
  have hd := (H.synchronized j hj).failure.failed.detect
  rw [hi] at hd
  exact detects.mp hd (correct _)


variable {X Y Z : ℕ → Word}

theorem Group.height (H : Group F n d L φ T p branch a b' e X Y Z) : L < n := by
  have hh := H.bounds.1
  unfold N span at hh
  omega

theorem Group.same_length (H : Group F n d L φ T p branch a b' e X Y Z)
    (hi : i ∈ T) :
    (X i).length = n ∧ (Y i).length = (Z i).length ∧
      (Y i).length + (if branch then delta (N (span L φ)) else 0) = n := by
  obtain ⟨h,hx,_⟩ := H.synchronized i hi
  exact ⟨hx,h.lengths.1,h.lengths.2.trans hx⟩

theorem Group.location (H : Group F n d L φ T p true a b' e X Y Z) (hi : i ∈ T) :
    p + 2*delta (N (span L φ)) ≤ n ∧
    At p (delta (N (span L φ))) (X i) (Y i) (Z i) ∧
    Y i ≠ Z i ∧ Right F (Y i) ∧ Right F (Z i) := by
  obtain ⟨h,hx,_⟩ := H.synchronized i hi
  have hf := (h.genuine rfl).2
  exact ⟨hf.1.offset.trans_eq hx,hf⟩

theorem Group.calibrated (H : Group F n d L φ T p branch a b' e X Y Z)
    (hc : ∀ x, Thin x → Right F x) : branch = true := by
  obtain ⟨i,hi⟩ := card_pos.mp ((Nat.zero_le _).trans_lt H.many)
  have hh := (H.synchronized i hi).failure
  cases branch
  · exact (hh.error (hc _ (hh.terminal rfl).2.1)).elim
  rfl

theorem Group.names_disjoint (H : Group F n d L φ T p branch a b' e X Y Z)
    (hi : i ∈ T) (hj : j ∈ T) (hne : i ≠ j)
    (hx : x ∈ [X i,Y i,Z i]) (hy : y ∈ [X j,Y j,Z j]) :
    List.Disjoint (formula x).vars (formula y).vars :=
  ((H.synchronized i hi).failure.all hx).disjoint ((H.synchronized j hj).failure.all hy) hne

theorem Group.separates (H : Group F n d L φ T p branch a b' e X Y Z)
    (hi : i ∈ T) (hj : j ∈ T) (hne : i ≠ j)
    (hx : x ∈ [X i,Y i,Z i]) (hy : y ∈ [X j,Y j,Z j]) :
    formula x ≠ formula y ∧ x ≠ y := by
  have hd := ((H.synchronized i hi).failure.all hx).separates
    ((H.synchronized j hj).failure.all hy) hne
  exact ⟨hd,fun he => hd (congrArg formula he)⟩

theorem Group.indexed {l : ℕ}
    (H : Group (Uniform.Search.base l) n d L φ T p branch a b' e X Y Z) (hi : i ∈ T) :
    pIndexed (l,X i) = a ∧ pIndexed (l,Y i) = b' ∧ pIndexed (l,Z i) = e ∧
    conflict (X i) (Y i) (Z i) a b' e = true := by
  obtain ⟨h,_,hx,hy,hz⟩ := H.synchronized i hi
  have h₁ : pIndexed (l,X i) = a := Bool.eq_iff_iff.mpr hx
  have h₂ : pIndexed (l,Y i) = b' := Bool.eq_iff_iff.mpr hy
  have h₃ : pIndexed (l,Z i) = e := Bool.eq_iff_iff.mpr hz
  refine ⟨h₁,h₂,h₃,?_⟩
  rw [← h₁,← h₂,← h₃]
  exact (conflict_iff (fun w => pIndexed (l,w)) _ _ _).mpr h.failed

theorem Group.untouched (H : Group F n d L φ T p branch a b' e X Y Z)
    {α : Type*} (used : Word → α → Prop)
    (hd : ∀ ⦃i j⦄, i ∈ T → j ∈ T → i ≠ j →
      ∀ ⦃x y⦄, x ∈ [X i,Y i,Z i] → y ∈ [X j,Y j,Z j] → ∀ u, used x u → ¬used y u)
    (E : Finset α) :
    ∃ U ⊆ T, T.card ≤ U.card + E.card ∧ (n+1)^d < U.card + E.card ∧
      ∀ i ∈ U, ∀ x ∈ [X i,Y i,Z i], ∀ u ∈ E, ¬ used x u := by
  let P (i : ℕ) := ∀ x ∈ [X i,Y i,Z i], ∀ u ∈ E, ¬ used x u
  let V := T.filter fun i => ¬P i
  have hp (i : V) : ∃ u : E, ∃ x ∈ [X i.val,Y i.val,Z i.val], used x u.val := by
    have hh := (mem_filter.mp i.property).2
    unfold P at hh
    push Not at hh
    obtain ⟨x,hx,u,hu,he⟩ := hh
    exact ⟨⟨u,hu⟩,x,hx,he⟩
  choose f hf using hp
  have hinj : Function.Injective f := by
    intro i j he
    obtain ⟨x,hx,h₁⟩ := hf i
    obtain ⟨y,hy,h₂⟩ := hf j
    rw [he] at h₁
    exact Subtype.ext (of_not_not fun hne => hd
      (mem_filter.mp i.property).1 (mem_filter.mp j.property).1 hne hx hy _ h₁ h₂)
  have hc : V.card ≤ E.card := by simpa using Fintype.card_le_of_injective _ hinj
  have hr : T.card ≤ (T.filter P).card + E.card := by
    rw [← card_filter_add_card_filter_not (s:=T) P]
    exact Nat.add_le_add_left hc _
  exact ⟨T.filter P,filter_subset _ _,hr,H.many.trans_le hr,fun _ hi => (mem_filter.mp hi).2⟩


theorem Group.robust_names (H : Group F n d L φ T p branch a b' e X Y Z) (E : Finset ℕ) :
    ∃ U ⊆ T, T.card ≤ U.card + E.card ∧
      ∀ i ∈ U, (∀ x ∈ [X i,Y i,Z i], ∀ v ∈ E, v ∉ (formula x).vars) ∧
        ∀ G, (∀ x : Word, x.length ≤ n → (∀ v ∈ E, v ∉ (formula x).vars) →
          (x ∈ F ↔ x ∈ G)) → Fails G (X i) (Y i) (Z i) := by
  obtain ⟨U,hU,hc,_,hh⟩ := H.untouched (fun x v => v ∈ (formula x).vars)
    (fun _ _ hi hj hn _ _ hx hy _ hv hv' => H.names_disjoint hi hj hn hx hy hv hv') E
  refine ⟨U,hU,hc,fun i hi => ⟨hh _ hi,fun G hg => ?_⟩⟩
  obtain ⟨hf,hl,_⟩ := H.synchronized i (hU hi)
  exact hf.failed.congr (hg _ hl.le (hh _ hi _ (by simp)))
    (hg _ (hf.failed.lengths.1.trans_eq hl) (hh _ hi _ (by simp)))
    (hg _ (hf.failed.lengths.2.trans_eq hl) (hh _ hi _ (by simp)))

theorem Group.robust_formulas (H : Group F n d L φ T p branch a b' e X Y Z)
    (E : Finset Formula) :
    ∃ U ⊆ T, T.card ≤ U.card + E.card ∧
      ∀ i ∈ U, ∀ x ∈ [X i,Y i,Z i], formula x ∉ E := by
  obtain ⟨U,hU,hc,_,hh⟩ := H.untouched (fun x v => formula x = v)
    (fun _ _ hi hj hn _ _ hx hy _ hx' hy' =>
      (H.separates hi hj hn hx hy).1 (hx'.trans hy'.symm)) E
  exact ⟨U,hU,hc,fun _ hi _ hx he => hh _ hi _ hx _ he rfl⟩

end QGCT.Consistency.Bands