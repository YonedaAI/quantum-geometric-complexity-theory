module

public import QGCT.Consistency.Peers

/-!
# A common set of columns with many executable failures

With 2^c preprocessors, a quota of 2^s distinct positive errors
in a column costs s extra bits in the bound. The decoder can be
selected separately at every column, can conjoin its answers,
and can declare arbitrary exceptions in advance.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Messages

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix hiding entry
open QGCT.Deletion hiding block

variable {d p q m n b k j : ℕ} {x y z : Word}

open QGCT.Catalog.Split QGCT.Consistency.Frame QGCT.Consistency.Locks

variable {K h r t T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q} {G : Word → BitString K}


variable {I : Type*} [Fintype I] {A : I → Word → Word} {E : Finset Word}
    {u c s : ℕ} {w : Word} {L : Word → Word}

def Ceiling (L : Word → Word) (w : Word) (d p u : ℕ) :=
  ∀ R : Finset (Name d), Separates L w p R → R.card < 2^u

theorem Ceiling.few (H : Ceiling L w d p u) (R : Finset (Name d)) (q : ℕ) :
    (thin L w p R q).card ≤ (2^u-1)*q := by
  obtain ⟨A,ha,hv,hc⟩ := cover L w p (thin L w p R q)
  have hb : A.card ≤ 2^u-1 := Nat.le_sub_one_of_lt (H _ hv)
  refine (card_le_card hc).trans (le_trans ?_ (Nat.mul_le_mul_right q hb))
  apply card_biUnion_le_card_mul
  intro i hi
  have hx : peers L w p (thin L w p R q) i ⊆ peers L w p R i :=
    fun _ hj => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hj).1).1,(mem_filter.mp hj).2⟩
  exact (card_insert_le _ _).trans (Nat.succ_le_of_lt
    ((card_le_card hx).trans_lt (mem_filter.mp (ha hi)).2))

theorem plentiful (H : ∀ a, Ceiling (A a) top d p u) (E : Finset Word) (q : ℕ) :
    ∃ V : Finset (Name d), 2^d ≤ Fintype.card I*((2^u-1)*q)+E.card+V.card ∧
      ∀ l ∈ V, Plentiful A E p q l := by
  let R := (univ : Finset (Name d))
  let D := univ.biUnion (fun a => thin (A a) top p R q)
  let F := D ∪ damaged E p R
  refine ⟨R \ F,?_,?_⟩
  · have hd : D.card ≤ Fintype.card I*((2^u-1)*q) := by
      rw [← card_univ]
      apply card_biUnion_le_card_mul
      exact fun a _ => (H a).few R q
    have hf := (card_union_le D (damaged E p R)).trans (Nat.add_le_add hd (damaged_le E p R))
    have hr : R.card = 2^d := by simp [R,Name]
    have hv := card_sdiff_add_card_eq_card (show F ⊆ R from subset_univ _)
    change F.card ≤ _ at hf
    omega
  intro l hl
  obtain ⟨hl,hf⟩ := mem_sdiff.mp hl
  constructor
  · exact fun i x hx he => hf (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hl,i,x,he,hx⟩)))
  exact fun a => le_of_not_gt (fun h => hf (mem_union.mpr (Or.inl
    (mem_biUnion.mpr ⟨a,mem_univ _,mem_filter.mpr ⟨hl,h⟩⟩))))

theorem numerous (H : ∀ a, Ceiling (A a) top d p u) (E : Finset Word)
    (hi : Fintype.card I ≤ 2^c) (hw : u+c+s+r ≤ d) :
    ∃ V : Finset (Name d), 2^d+2^(c+s) ≤ 2^(d-r)+E.card+V.card ∧
      ∀ l ∈ V, Plentiful A E p (2^s) l := by
  obtain ⟨V,hv,h⟩ := plentiful H E (2^s)
  refine ⟨V,?_,h⟩
  have ht : Fintype.card I*((2^u-1)*2^s)+2^(c+s) ≤ 2^(d-r) := by
    apply (Nat.add_le_add_right (Nat.mul_le_mul_right _ hi) _).trans
    calc
      _ = (2^u-1+1)*2^(c+s) := by rw [pow_add]; ring
      _ = 2^(u+(c+s)) := by rw [Nat.sub_add_cancel (Nat.two_pow_pos _),pow_add 2 u]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem simultaneous (H : ∀ a, Cheap (A a) n K b t) (E : Finset Word)
    (hn : 315 ≤ n) (hi : Fintype.card I ≤ 2^c)
    (hb : 32*t < (n-299-16*(c+s+r+b+K))^2) :
    ∃ d p, Frame.Scene n d p ∧
      ∃ V : Finset (Name d), 2^d+2^(c+s) ≤ 2^(d-r)+E.card+V.card ∧
        ∀ l ∈ V, Plentiful A E p (2^s) l ∧
          ∀ f, Reads A E p l f → Flaws f E p (2^s) l := by
  obtain ⟨d,p,hs⟩ := Frame.every_length hn
  obtain ⟨hw,ht⟩ := hs.threshold hb
  have he : top.length+span d p = n := by rw [top_size,hs.placed]
  have hd (i : Name d) : entry top p i i ∉ Prefix.sat.language :=
    fun h => (top_correct p hs.wide i i).mp h rfl
  have hc (a : I) : Ceiling (A a) top d p (d-(c+s+r+b+K)+(b+K)) :=
    fun _ hv => (H a).sparse he hd hv ht
  obtain ⟨V,hv,h⟩ := numerous (s := s) (r := r) hc E hi (by omega)
  exact ⟨d,p,hs,V,hv,fun l hl => ⟨h l hl,fun _ hf => (h l hl).flaws hs.wide hf⟩⟩

end QGCT.Consistency.Messages
