module

public import QGCT.Quantum.ProbeBound
public import Cslib.Computability.Circuit.Boolean.Synthesis

/-!
# A limitation of the disjoint tests

For a fixed partition, a single small shared circuit passes every test
for every choice of all three base cycles. It infers the two requested
labels from the edges within A and B. It needs no permutation as advice.
The same circuit accepts a graph with a zero row.
-/

@[expose] public section

noncomputable section

open Finset Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean QGCT.BooleanSemantics

namespace QGCT.Quantum.Pivot

variable {m t : ℕ} {A B D X : Finset (Fin m)}

def edge (v : Bool) (i j : Fin m) : Fin (m*m) :=
  if v then finProdFinEquiv (j,i) else finProdFinEquiv (i,j)

/-- Detect the endpoint of a request, in either orientation. -/
def label (D : Finset (Fin m)) (v : Bool) (a : ↥X) : BooleanFunction (m*m) :=
  fun x => decide (∃ p ∈ (univ : Finset ↥D), x (edge v p.val a.val) = true)

/-- Move once along the appropriate base cycle to recover the table label. -/
def select (D : Finset (Fin m)) (v : Bool) (i : ↥X) : BooleanFunction (m*m) :=
  fun x => decide (∃ a ∈ (univ : Finset ↥X), (x (edge v i.val a.val) && label D v a x) = true)

def decoder (A B D : Finset (Fin m)) : BooleanFunction (m*m) :=
  fun x => decide (∃ u ∈ (univ : Finset (↥A × ↥B)),
    ((select D false u.1 x && select D true u.2 x) &&
      x (finProdFinEquiv (u.1.val,u.2.val))) = true)

@[simp] lemma label_iff {v : Bool} {a : ↥X} {x : BitString (m*m)} :
    label D v a x = true ↔ ∃ p : ↥D, x (edge v p.val a.val) = true := by simp [label]

@[simp] lemma select_iff {v : Bool} {i : ↥X} {x : BitString (m*m)} :
    select D v i x = true ↔ ∃ a : ↥X,
      x (edge v i.val a.val) = true ∧ label D v a x = true := by
  simp only [select,decide_eq_true_eq,mem_univ,true_and,Bool.and_eq_true]

@[simp] lemma decoder_iff {x : BitString (m*m)} : decoder A B D x = true ↔
    ∃ i : ↥A, ∃ j : ↥B, select D false i x = true ∧ select D true j x = true ∧
      x (finProdFinEquiv (i.val,j.val)) = true := by
  simp only [decoder,decide_eq_true_eq,mem_univ,true_and,Bool.and_eq_true,
    Prod.exists,and_assoc]

private lemma selector_cost (X D : Finset (Fin m)) (v : Bool) :
    Synthesis interpretation (inputs (m*m)) (Set.range (select (X := X) D v))
      (X.card * (D.card+1) + X.card * (X.card*2+1)) := by
  have hl (a : ↥X) : Synthesis interpretation (inputs (m*m)) {label D v a} (D.card+1) := by
    simpa only [sum_const,card_univ,Fintype.card_coe,smul_eq_mul,zero_add,mul_one] using! Synthesis.exists_mem univ
      (fun p : ↥D => fun x : BitString (m*m) => x (edge v p.val a.val)) (fun _ => 0)
      (s := inputs _) (fun _ _ => Synthesis.of_mem ⟨_,rfl⟩)
  let S := inputs (m*m) ∪ Set.range (label (X := X) D v)
  have hs (i : ↥X) : Synthesis interpretation S {select D v i} (X.card*2+1) := by
    have h (a : ↥X) :
        Synthesis interpretation S {fun x => x (edge v i.val a.val) && label D v a x} 1 := by
      have hf : Synthesis interpretation S {fun x => x (edge v i.val a.val)} 0 :=
        Synthesis.of_mem (Or.inl ⟨_,rfl⟩)
      exact hf.and (Synthesis.of_mem (Or.inr ⟨_,rfl⟩))
    simpa only [sum_const,card_univ,Fintype.card_coe,smul_eq_mul] using! Synthesis.exists_mem univ
      (fun a : ↥X => fun x => x (edge v i.val a.val) && label D v a x)
      (fun _ => 1) (fun a _ => h a)
  simpa [S] using (Synthesis.family _ _ hl).trans (Synthesis.family _ _ hs)

def budget (A B D : Finset (Fin m)) : ℕ :=
  A.card * (D.card+1) + A.card * (A.card*2+1) +
    (B.card * (D.card+1) + B.card * (B.card*2+1)) + (A.card * B.card * 3+1)

theorem synthesize (A B D : Finset (Fin m)) :
    Synthesis interpretation (inputs (m*m)) {decoder A B D} (budget A B D) := by
  apply ((selector_cost A D false).union (selector_cost B D true)).trans
  let S := inputs (m*m) ∪ (Set.range (select (X := A) D false) ∪
    Set.range (select (X := B) D true))
  have h (u : ↥A × ↥B) : Synthesis interpretation S
      {fun x => (select D false u.1 x && select D true u.2 x) &&
        x (finProdFinEquiv (u.1.val,u.2.val))} 2 := by
    have hf : Synthesis interpretation S {select D false u.1} 0 :=
      Synthesis.of_mem (Or.inr (Or.inl ⟨_,rfl⟩))
    have hg : Synthesis interpretation S {select D true u.2} 0 :=
      Synthesis.of_mem (Or.inr (Or.inr ⟨_,rfl⟩))
    exact (hf.and hg).and (Synthesis.of_mem (Or.inl ⟨_,rfl⟩))
  simpa only [sum_const,card_univ,Fintype.card_coe,Fintype.card_prod,smul_eq_mul] using! Synthesis.exists_mem univ (fun u : ↥A × ↥B =>
    fun x => (select D false u.1 x && select D true u.2 x) &&
      x (finProdFinEquiv (u.1.val,u.2.val))) (fun _ => 2) (fun u _ => h u)


namespace Layout

variable (L : Layout A B D) (p : ↥D) (d : ↥A × ↥B → Bool) (u : ↥A × ↥B)

private lemma first_row (i : ↥A) (q : Fin m) :
    (L.probes p).input d u (finProdFinEquiv (i.val,q)) = true ↔
      q = L.perm i.val ∨ ∃ j : ↥B, q = L.perm j.val ∧ d (i,j) = true := by
  rw [L.test_iff,base,request]
  constructor
  · rintro ((h | ⟨a,b,ha,hb,he⟩) | (⟨h,_⟩ | ⟨h,_⟩))
    · exact Or.inl h
    · exact Or.inr ⟨b,hb,(Subtype.ext ha : i = a).symm ▸ he⟩
    · exact (disjoint_left.mp L.ad i.property (h.symm ▸ p.property)).elim
    · exact (disjoint_left.mp L.ab i.property (h.symm ▸ u.2.property)).elim
  · rintro (h | ⟨j,h,he⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨i,j,rfl,h,he⟩)

private lemma second_row (j : ↥B) (q : Fin m) :
    (L.probes p).input d u (finProdFinEquiv (j.val,q)) = true ↔
      q = L.perm j.val ∨ j = u.2 ∧ q = L.perm p.val := by
  rw [L.test_iff,base,request]
  constructor
  · rintro ((h | ⟨a,_,ha,_,_⟩) | (⟨h,_⟩ | ⟨h,hq⟩))
    · exact Or.inl h
    · exact (disjoint_right.mp L.ab j.property (ha.symm ▸ a.property)).elim
    · exact (disjoint_left.mp L.bd j.property (h.symm ▸ p.property)).elim
    · exact Or.inr ⟨Subtype.ext h,hq⟩
  · rintro (h | ⟨rfl,h⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inr ⟨rfl,h⟩)

private lemma label_first (a : ↥A) :
    label D false a ((L.probes p).input d u) = true ↔ a.val = L.perm u.1.val := by
  rw [label_iff]
  constructor
  · rintro ⟨q,h⟩
    simp only [edge,Bool.false_eq_true,ite_false,L.test_iff,base,request] at h
    rcases h with (h | ⟨i,_,hi,_,_⟩) | (⟨_,h⟩ | ⟨h,_⟩)
    · exact (disjoint_left.mp L.ad a.property (h.symm ▸ L.third.1.mapsTo q.property)).elim
    · exact (disjoint_right.mp L.ad q.property (hi.symm ▸ i.property)).elim
    · exact h
    · exact (disjoint_right.mp L.bd q.property (h.symm ▸ u.2.property)).elim
  · intro h
    exact ⟨p,(L.test_iff p d u p.val a.val).mpr (Or.inr (Or.inl ⟨rfl,h⟩))⟩

private lemma label_second (a : ↥B) :
    label D true a ((L.probes p).input d u) = true ↔ a = u.2 := by
  rw [label_iff]
  constructor
  · rintro ⟨q,h⟩
    rcases (L.second_row p d u a q.val).mp h with h | ⟨h,_⟩
    · exact (disjoint_right.mp L.bd q.property (h.symm ▸ L.second.1.mapsTo a.property)).elim
    · exact h
  · rintro rfl
    exact ⟨⟨L.perm p.val,L.third.1.mapsTo p.property⟩,
      (L.second_row p d u _ _).mpr (Or.inr ⟨rfl,rfl⟩)⟩

private lemma select_first (i : ↥A) :
    select D false i ((L.probes p).input d u) = true ↔ i = u.1 := by
  rw [select_iff]
  constructor
  · rintro ⟨a,ha,h⟩
    have he := (L.label_first p d u a).mp h
    rcases (L.first_row p d u i _).mp ha with hq | ⟨b,hq,_⟩
    · exact Subtype.ext (L.perm.injective (hq.symm.trans he))
    · exact (disjoint_left.mp L.ab a.property (hq.symm ▸ L.second.1.mapsTo b.property)).elim
  · rintro rfl
    exact ⟨⟨L.perm u.1.val,L.first.1.mapsTo u.1.property⟩,
      (L.first_row p d u u.1 _).mpr (Or.inl rfl),(L.label_first p d u _).mpr rfl⟩

private lemma select_second (j : ↥B) :
    select D true j ((L.probes p).input d u) = true ↔ j.val = L.perm u.2.val := by
  rw [select_iff]
  constructor
  · rintro ⟨a,ha,h⟩
    have he := (L.label_second p d u a).mp h
    rcases (L.second_row p d u a j.val).mp ha with hq | ⟨_,hq⟩
    · exact he ▸ hq
    · exact (disjoint_left.mp L.bd j.property (hq.symm ▸ L.third.1.mapsTo p.property)).elim
  · intro h
    exact ⟨u.2,(L.second_row p d u _ _).mpr (Or.inl h),(L.label_second p d u _).mpr rfl⟩

theorem decoder_reads : (L.probes p).Reads (decoder A B D) := by
  intro d u
  apply Bool.eq_iff_iff.mpr
  rw [decoder_iff]
  constructor
  · rintro ⟨i,j,hi,hj,he⟩
    have ha := (L.select_first p d u i).mp hi
    have hb := (L.select_second p d u j).mp hj
    rcases (L.first_row p d u i _).mp he with h | ⟨b,h,hd⟩
    · exact (disjoint_right.mp L.ab j.property (h.symm ▸ L.first.1.mapsTo i.property)).elim
    · have heq : b = u.2 := Subtype.ext (L.perm.injective (h.symm.trans hb))
      rw [ha,heq] at hd
      exact hd
  · intro he
    let j : ↥B := ⟨L.perm u.2.val,L.second.1.mapsTo u.2.property⟩
    exact ⟨u.1,j,(L.select_first p d u _).mpr rfl,(L.select_second p d u j).mpr rfl,
      (L.first_row p d u _ _).mpr (Or.inr ⟨u.2,rfl,he⟩)⟩

end Layout

/-- Choose an unused pivot and delete the whole row. This never
eliminates the decoder's indicated three-edge witness. -/
theorem Split.counterexample (Y : Split m t) (ht : 2 ≤ t) :
    ∃ x, decoder Y.A Y.B Y.D x = true ∧ directedHamiltonian m x = false := by
  obtain ⟨i,j⟩ := (Y.nonempty (by omega)).some
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < Y.D.card by rw [Y.third]; omega)
  obtain ⟨q,hq,hqp⟩ := exists_mem_ne (show 1 < Y.D.card by rw [Y.third]; omega) p
  let x : BitString (m*m) := fun k => decide ((finProdFinEquiv.symm k).1 ≠ q)
  have he (r s : Fin m) : x (finProdFinEquiv (r,s)) = true ↔ r ≠ q := by
    simp only [x,Equiv.symm_apply_apply,decide_eq_true_eq]
  have hi : i.val ≠ q := fun h => disjoint_left.mp Y.diagram.ad i.property (h.symm ▸ hq)
  have hj : j.val ≠ q := fun h => disjoint_left.mp Y.diagram.bd j.property (h.symm ▸ hq)
  refine ⟨x,decoder_iff.mpr ⟨i,j,?_,?_,(he _ _).mpr hi⟩,?_⟩
  · exact select_iff.mpr ⟨i,(he _ _).mpr hi,label_iff.mpr ⟨⟨p,hp⟩,(he _ _).mpr hqp.symm⟩⟩
  · exact select_iff.mpr ⟨j,(he _ _).mpr hj,label_iff.mpr ⟨⟨p,hp⟩,(he _ _).mpr hj⟩⟩
  · apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨ρ,_,hρ⟩ := directedHamiltonian_iff.mp h
    exact (he _ _).mp (hρ q) rfl

/-- A single shared circuit passes every probe for every choice of the
three cycles on this partition, yet fails on a graph with a zero row. -/
theorem Split.small_decoder (Y : Split (3*t) t) (ht : 2 ≤ t) :
    ∃ C : Circuit signature (3*t*(3*t)) 1,
      C.size ≤ 9*t^2 + 4*t + 1 ∧
      (∀ L : Layout Y.A Y.B Y.D, ∀ p d u,
        C.eval interpretation ((L.probes p).input d u) 0 = d u) ∧
      ¬ C.Computes interpretation (single (directedHamiltonian (3*t))) := by
  obtain ⟨C,hc,hs⟩ := (synthesize Y.A Y.B Y.D).exists_circuit
  refine ⟨C,hs.trans_eq ?_,?_,?_⟩
  · have hall := congrArg Finset.card Y.diagram.cover
    have hd : Disjoint (Y.A ∪ Y.B) Y.D := disjoint_union_left.mpr ⟨Y.diagram.ad,Y.diagram.bd⟩
    rw [card_union_of_disjoint hd,card_union_of_disjoint Y.diagram.ab,
      card_univ,Fintype.card_fin,Y.first,Y.third] at hall
    rw [budget,Y.first,Y.third,show Y.B.card = t by omega]
    ring
  · intro L p d u
    rw [hc,single_apply]
    exact L.decoder_reads p d u
  · intro h
    obtain ⟨x,hx,hy⟩ := Y.counterexample ht
    have he := congrFun ((hc x).symm.trans (h x)) 0
    simp [hx,hy] at he

end QGCT.Quantum.Pivot
