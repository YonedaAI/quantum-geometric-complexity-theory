module

public import QGCT.Gap.IsolationFees

/-!
# Bounding the number of distinct nonconstant signals

Count functions up to complementation. A unary line adds
no new nonconstant class. Every internal vertex of a trimmed
normalized graph with nonzero output belongs to such a class.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Certificate

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

open QGCT.Masking (shift)
variable {D : BitString n → Prop} {P : Scheme D} {f x y z : Wire n}
  {A U V : Finset (Wire n)} {a : BitString n} {p : Program signature n k}
  {e : Vertex ⊕ Fin r ≃ Fin n} {g : Wire r} {b : BitString r}
  {W B : Finset (Wire r)} {q : Program signature r m}

local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

def classes (A : Finset (Wire n)) := (A.image normalize).erase (fun _ => false)

theorem classes_insert (A : Finset (Wire n)) (x : Wire n) :
    (classes (insert x A)).card ≤ (classes A).card + 1 := by
  have h : classes (insert x A) ⊆ insert (normalize x) (classes A) := by
    intro y hy
    obtain ⟨hn,hy⟩ := mem_erase.mp hy
    rw [image_insert,mem_insert] at hy
    exact mem_insert.mpr (hy.imp_right fun h => mem_erase.mpr ⟨hn,h⟩)
  exact (card_le_card h).trans (card_insert_le _ _)

theorem classes_free (h : normalize x = (fun _ => false) ∨ normalize x ∈ A.image normalize) :
    classes (insert x A) ⊆ classes A := by
  intro y hy
  obtain ⟨hn,hy⟩ := mem_erase.mp hy
  rw [image_insert,mem_insert] at hy
  refine mem_erase.mpr ⟨hn,?_⟩
  rcases hy with rfl|hy
  · exact h.resolve_left hn
  exact hy

theorem classes_gate (o : Op) (v : Fin (signature.Arity o) → Wire n) (hv : ∀ i, v i ∈ A) :
    (classes (insert (applyGate o v) A)).card ≤ (classes A).card + bcost o := by
  cases o with
  | and => exact classes_insert _ _
  | or => exact classes_insert _ _
  | const c =>
    apply card_le_card
    exact classes_free (Or.inl (by funext s; change (c ^^ c) = false; simp))
  | not =>
    apply card_le_card
    apply classes_free
    right
    have he : normalize (applyGate Op.not v) = normalize (v 0) := by
      funext s
      change ((!v 0 s) ^^ (!v 0 (ground n))) = (v 0 s ^^ v 0 (ground n))
      simp
    rw [he]
    exact mem_image_of_mem _ (hv 0)

theorem classes_palette (a : BitString n) (p : Program signature n k) :
    (classes (palette a p)).card ≤ n + p.cost bcost := by
  induction p with
  | empty =>
    apply card_erase_le.trans
    exact card_image_le.trans (card_palette _ _)
  | gate p l ih =>
    let v := fun i => p.wireFunction interpretation (l.wires i) ∘ shift a
    have hv (i) : v i ∈ palette a p := in_palette _ ⟨l.wires i,rfl⟩
    rw [palette,Program.cost_gate,← Nat.add_assoc]
    exact (classes_gate l.op v hv).trans (Nat.add_le_add_right ih _)

theorem classes_union (U A : Finset (Wire n)) :
    (classes (U ∪ A)).card ≤ U.card + (classes A).card := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert x U hx ih =>
    rw [insert_union,card_insert_of_notMem hx]
    exact (classes_insert _ _).trans (by omega)

theorem nonzero_input (hl : ∀ u ∈ P.all, u (ground n) = false) (hz : z ∈ P.gates) (hx : x ∈ P.args z) : x ≠ (fun _ => false) := by
  intro he
  have hn : z ≠ (fun _ => false) := by
    intro hu
    exact (P.lower hz hx).ne (congrArg P.rank (he.trans hu.symm))
  have hu (y : Wire n) (hy : y ∈ P.args z) (hh : ∀ s t, z s ≠ z t → y s ≠ y t) : False := by
    have hz' := normalized_eq (hl _ (P.node hz))
    have hy' := normalized_eq (hl _ (P.source hz hy))
    have ha : normalize z = normalize y := unary (by rwa [hz',hy']) (by rwa [hz'])
    rw [hz',hy'] at ha
    exact (P.lower hz hy).ne (congrArg P.rank ha.symm)
  obtain ⟨u,v,_,h,hg⟩ := P.valid _ hz
  rw [h,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl
  · exact hu v (by simp [h]) fun s t hn => (hg.dep s t hn).resolve_left (by simp [he])
  exact hu u (by simp [h]) fun s t hn => (hg.dep s t hn).resolve_right (by simp [he])

theorem nonzero_trimmed (hl : ∀ u ∈ P.all, u (ground n) = false) (ht : P.Trimmed f) (hf : f ≠ (fun _ => false)) (hx : x ∈ P.all) :
    x ≠ (fun _ => false) := by
  rcases P.mem_all.mp hx with hi|hg
  · obtain ⟨i,rfl⟩ := mem_base.mp hi
    exact fun h => primary_varies i ⟨false,h⟩
  by_cases he : x = f
  · exact he.symm ▸ hf
  obtain ⟨z,hz,hu⟩ := ht.used x hg he
  exact nonzero_input hl hz hu

theorem classes_diagram (T : Diagram D A) (h : ∀ i, source i ∘ shift a ∈ A)
    (ht : T.scheme.Trimmed f) (hf : f ≠ (fun _ => false)) :
    n + T.scheme.gates.card ≤ (classes A).card := by
  have hl (u) (hu : u ∈ T.scheme.all) : u (ground n) = false := by
    obtain ⟨v,hv⟩ := colors_nonempty T h hu
    rw [← (mem_filter.mp hv).2,normalized]
  have hh : T.scheme.all ⊆ classes A := by
    intro x hx
    obtain ⟨u,hu⟩ := colors_nonempty T h hx
    exact mem_erase.mpr ⟨nonzero_trimmed hl ht hf hx,mem_image.mpr ⟨u,mem_filter.mp hu⟩⟩
  have he : Disjoint (base n) T.scheme.gates :=
    disjoint_left.mpr (fun x hx hg => T.fresh _ hg hx)
  have := card_le_card hh
  rwa [Net.all,card_union_of_disjoint he,base_card] at this


variable {c d : ℕ}

def Precise (a : BitString n) (f : Wire n) (c d : ℕ) :=
  ∃ k, ∃ p : Program signature n k, ∃ W : Finset (Wire n),
    W.Nonempty ∧ (∀ w ∈ W, Stock a p w) ∧ alarm W = f ∧
      k + W.card ≤ c + 1 ∧ p.cost bcost + W.card ≤ d + 1

theorem Precise.weaken (h : Precise a f c d) {i j : ℕ} (hc : c ≤ i) (hd : d ≤ j) :
    Precise a f i j := by
  obtain ⟨k,p,U,hu,hs,hf,hb,hd'⟩ := h
  exact ⟨k,p,U,hu,hs,hf,by omega,by omega⟩

theorem Precise.simple (h : Precise a f c d) : Proves a f c := by
  obtain ⟨k,p,U,hu,hs,hf,hb,_⟩ := h
  exact ⟨k,p,U,hu,hs,hf,hb⟩

theorem Proves.precise (h : Proves a f c) : Precise a f c c := by
  obtain ⟨k,p,U,hu,hs,hf,hb⟩ := h
  have hc := p.cost_binaryCost_add_notCost.le.trans p.cost_nonconstantCost_le
  exact ⟨k,p,U,hu,hs,hf,hb,by omega⟩

theorem Precise.direct (h : f (ground n) = false) (hp : f ∘ shift a ∈ available interpretation p) :
    Precise a f k (p.cost bcost) := by
  refine ⟨_,p,{f},singleton_nonempty _,?_,by rw [alarm_one,normalized_eq h],by simp,by simp⟩
  intro w hw
  obtain rfl := mem_singleton.mp hw
  exact ⟨_,hp,by funext x; simp [shift_cancel]⟩

theorem diagram_at (hc : Precise a f c d) (ha : ∃ s, f s = true) :
    ∃ A : Finset (Wire n), (∀ i, source i ∘ shift a ∈ A) ∧
    ∃ T : Diagram (Negative f) A, T.scheme.Trimmed f ∧
      T.scheme.gates.card + fee A T.scheme ≤ c ∧ T.scheme.gates.card ≤ d := by
  obtain ⟨k,p,U,hu,hs,hf,hb,hb'⟩ := hc
  have hd (s) (h : Negative f s) : DetectorsQuiet U s := by
    change f s = false at h
    simpa [← hf,alarm] using h
  obtain ⟨K,hK,h⟩ := merges hu hd
  let A := K ∪ palette a p
  have hp : palette a p ⊆ A := subset_union_right
  have hw (u) (hu' : u ∈ U) : u ∈ palette a p := by
    obtain ⟨x,hx,rfl⟩ := hs _ hu'
    exact in_palette _ hx
  obtain ⟨P,hP⟩ := h A _ subset_union_left hw (encoded _ hp)
  have hh := hP _ (Set.mem_insert _ _)
  rw [normalized_eq (alarm_ground U),hf] at hh
  obtain ⟨s,ha⟩ := ha
  have hn : f ≠ (fun _ => false) := by intro hh; simp [hh] at ha
  obtain ⟨T,hT,_⟩ := P.trim (hh.resolve_left hn)
  have hu : ∀ i, source i ∘ shift a ∈ A := fun i => hp (primary p a i)
  have ht : (Diagram.scheme T).Trimmed f := ⟨hT.output,hT.used⟩
  have hc : A.card ≤ n+c :=
    (card_union_le K (palette a p)).trans (by have := card_palette a p; omega)
  have hc' : (classes A).card ≤ n+d :=
    (classes_union K (palette a p)).trans (by have := classes_palette a p; omega)
  have hh := fee_le T hu
  have hh' := classes_diagram T hu ht hn
  exact ⟨A,hu,T,ht,by omega,by omega⟩

end QGCT.Gap.PairTests.Isolation.Certificate
