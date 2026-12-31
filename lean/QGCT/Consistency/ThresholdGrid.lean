module

public import QGCT.Consistency.LevelPoly

/-!
# Disjoint first-error families at the first possible degree

One row uses names from three separate intervals, with the
third index equal to the sum of the other two. Any two surviving
literals determine the row. Thus even allowing every possible
literal deletion, the shortening families of different tables
are disjoint.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Faces

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix QGCT.Deletion

variable {d p q m n b k j : ℕ} {F G : Set Word} {x y z : Word}

open Cslib.Complexity.UniformDiagonalization QGCT.Consistency.Benchmark

variable {A B C : Clause ℕ} {φ ψ ρ s t : Formula} {u v w : Term} {τ : ℕ → Bool}

namespace Grid

open Catalog.Split

abbrev Cell (n : ℕ) := Name n × Name n

abbrev Table (n d : ℕ) := Fin d → Cell n

def row (a : Cell n) : Clause ℕ :=
  [(4*2^n+a.1.val,true),(5*2^n+a.2.val,true),(6*2^n+a.1.val+a.2.val,true)]

def grid (f : Table n d) : Formula := List.ofFn fun i => row (f i)

theorem count (n d : ℕ) : Fintype.card (Table n d) = 2^(2*n*d) := by
  rw [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,← pow_add,← pow_mul,
    two_mul]

theorem regular_row (a : Cell n) :
    (row a).length = 3 ∧ ((row a).map Prod.fst).Nodup ∧ Width.Aligned (n+3) (row a) := by
  have hx := a.1.isLt
  have hy := a.2.isLt
  have hZ (v : ℕ) (h₀ : 4*2^n ≤ v) (h₁ : v < 8*2^n) : (encNat v).length = n+3 := by
    have hp : 2^(n+2) = 4*2^n := by rw [pow_add,Nat.mul_comm]; rfl
    let i : Name (n+2) := ⟨v-4*2^n,by omega⟩
    have he : number i = v := by unfold number i; simp only [hp]; omega
    exact he ▸ number_length i
  refine ⟨rfl,?_,?_⟩
  · simp [row]; omega
  intro v hv
  apply hZ <;> simp [row] at hv <;> rcases hv with rfl|rfl|rfl <;> simp <;> omega

theorem regular (f : Table n d) : Width.Regular (n+3) 3 (grid f) := by
  intro C hc
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
  exact regular_row _

theorem size (f : Table n d) : (grid f).length = d := List.length_ofFn

theorem degree_grid (f : Table n d) : degree (grid f) = d :=
  (exact_degree (regular f)).trans (size f)

theorem raw (f : Table n d) : (encCNF (grid f)).length = d*(24*n+103) := by
  have he (s) (h : Width.Regular (n+3) 3 s) :
      (encCNF s).length = s.length*(24*n+103) := by
    induction s with
    | nil => rw [List.length_nil,zero_mul]; rfl
    | cons C s ih =>
      have hh := ih fun _ hc => h _ (List.mem_cons_of_mem _ hc)
      obtain ⟨hC,_,ha⟩ := h _ List.mem_cons_self
      obtain ⟨u,v,w,rfl⟩ := Width.three hC
      have hu := ha u (by simp)
      have hv := ha v (by simp)
      have hw := ha w (by simp)
      have hz : (code []).length = 0 := rfl
      simp only [clause_cons,List.length_append,length_delimit,code_cons,token_length,
        hu,hv,hw,hz,hh,List.length_cons,Nat.add_mul,one_mul]
      omega
  rw [he _ (regular f),size]

theorem bright (f : Table n d) : Key (fun _ => true) (grid f) := by
  intro C hc
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
  rfl

theorem omitted (f : Table n (k+1)) : CNF.eval Fragment.dark (grid f) = false := by
  rw [grid,List.ofFn_succ,CNF.eval_cons]
  rfl

theorem missing (f : Table n (k+1)) : Missing (capped k) (n+3) (grid f) (fun _ => true) :=
  earliest (regular f) (size f) (bright f) (omitted f)

theorem row_case (h : B.Sublist [u,v,w]) (hb : 2 ≤ B.length) :
    B = [u,v,w] ∨ B = [u,v] ∨ B = [u,w] ∨ B = [v,w] := by
  rcases List.sublist_cons_iff.mp h with ht|⟨s,rfl,hs⟩
  · exact Or.inr (Or.inr (Or.inr (ht.eq_of_length (le_antisymm ht.length_le hb))))
  rcases List.sublist_cons_iff.mp hs with ht|⟨r,rfl,hr⟩
  · rcases List.sublist_singleton.mp ht with rfl|rfl
    · simp at hb
    exact Or.inr (Or.inr (Or.inl rfl))
  rcases List.sublist_singleton.mp hr with rfl|rfl
  · exact Or.inr (Or.inl rfl)
  exact Or.inl rfl

theorem row_unique {a b : Cell n} (h₁ : B.Sublist (row a)) (h₂ : B.Sublist (row b))
    (hh : 2 ≤ B.length) : a = b := by
  have hx := a.1.isLt
  have hy := a.2.isLt
  have hu := b.1.isLt
  have hv := b.2.isLt
  suffices a.1.val = b.1.val ∧ a.2.val = b.2.val from
    Prod.ext (Fin.ext this.1) (Fin.ext this.2)
  have h := row_case h₂ hh
  rcases row_case h₁ hh with rfl|rfl|rfl|rfl <;> simp at h <;> omega

theorem unique {f g : Table n d} (hf : Trim ψ (grid f)) (hg : Trim ψ (grid g)) :
    f = g := by
  unfold Trim at hf hg
  funext i
  have he : i.val < ψ.length := by rw [hf.length_eq,size]; exact i.isLt
  have h₁ := hf.get he (by rw [size]; exact i.isLt)
  have h₂ := hg.get he (by rw [size]; exact i.isLt)
  simp only [List.get_eq_getElem,grid,List.getElem_ofFn] at h₁ h₂
  exact row_unique h₁.1 h₂.1 h₁.2

theorem trim_value {f : Table n d} (h : Trim ψ (grid f)) : Key (fun _ => true) ψ := by
  intro B hB
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hB
  subst B
  unfold Trim at h
  have hh := h.get hi (by rw [← h.length_eq]; exact hi)
  simp only [List.get_eq_getElem,grid,List.getElem_ofFn] at hh
  rcases row_case hh.1 hh.2 with h|h|h|h <;> rw [h] <;> rfl

theorem accepted {f : Table n (k+1)} (h : Trim ψ (grid f)) (hne : ψ ≠ grid f) :
    encCNF ψ ∈ capped k := by
  have hm := (missing f).mixed
  have hd := h.shorter hm hne
  rw [degree_grid] at hd
  exact (covered (h.properties hm).1 (Nat.le_of_lt_succ hd)).mpr (trim_value h).sat


theorem first (f : Table n (k+1)) : FirstError (capped k) (n+3) (grid f) := by
  refine ⟨(missing f).mixed,fun h => (missing f).omitted (h.mpr (bright f).sat),?_⟩
  intro ψ hψ hd
  rw [degree_grid] at hd
  exact covered hψ (Nat.le_of_lt_succ hd)

theorem layer (h : (C.map Prod.fst).Nodup) (hl : C.length = 3) :
    ∃ D : Finset (Clause ℕ), D.card = 4 ∧
      ∀ B, B ∈ D ↔ B.Sublist C ∧ 2 ≤ B.length := by
  obtain ⟨u,v,w,rfl⟩ := Width.three hl
  have hv : v ≠ u := fun he => by simp [he] at h
  have hw : w ≠ v := fun he => by simp [he] at h
  refine ⟨{[u,v,w],[u,v],[u,w],[v,w]},by simp [hv.symm,hw.symm],?_⟩
  intro B
  simp only [mem_insert,mem_singleton]
  constructor
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨List.Sublist.refl _,by simp⟩
    · exact ⟨(((List.Sublist.refl _).cons _).cons_cons _).cons_cons _,le_rfl⟩
    · exact ⟨((List.Sublist.refl _).cons _).cons_cons _,le_rfl⟩
    exact ⟨(List.Sublist.refl _).cons _,le_rfl⟩
  exact fun hh => row_case hh.1 hh.2

theorem full_box (h : Width.Regular n 3 φ) :
    ∃ D : Finset Formula, D.card = 4^φ.length ∧ ∀ ψ, ψ ∈ D ↔ Trim ψ φ := by
  induction φ with
  | nil =>
    exact ⟨{[]},by simp,fun _ => by simp [Trim,List.forall₂_nil_right_iff]⟩
  | cons C φ ih =>
    obtain ⟨S,hs,hh⟩ := ih fun _ hc => h _ (List.mem_cons_of_mem _ hc)
    obtain ⟨hl,hn,_⟩ := h _ List.mem_cons_self
    obtain ⟨D,hd,he⟩ := layer hn hl
    let join (z : Clause ℕ × Formula) := z.1 :: z.2
    have hi : Function.Injective join := fun _ _ hf =>
      Prod.ext (List.cons.inj hf).1 (List.cons.inj hf).2
    refine ⟨(D ×ˢ S).image join,?_,?_⟩
    · rw [card_image_of_injective _ hi,card_product,hd,hs,List.length_cons,pow_succ,mul_comm]
    intro ψ
    constructor
    · intro hx
      obtain ⟨⟨B,ρ⟩,hz,rfl⟩ := mem_image.mp hx
      obtain ⟨hb,hρ⟩ := mem_product.mp hz
      exact .cons ((he _).mp hb) ((hh _).mp hρ)
    intro ht
    cases ht with
    | @cons B _ ψ _ hb hp =>
      exact mem_image.mpr ⟨(B,ψ),mem_product.mpr ⟨(he _).mpr hb,(hh _).mpr hp⟩,rfl⟩

variable {i : ℕ}

theorem packed (hi : Uniform.Search.base i = capped k) (n : ℕ) :
    ∃ S D : Table n (k+1) → Finset Formula,
      Pairwise (fun f g => Disjoint (D f) (D g)) ∧
      ∀ f, Consensus i (n+3) (grid f) (S f) ∧ S f ⊆ D f ∧ (D f).card = 4^(k+1) ∧
        ∀ ψ, ψ ∈ D f ↔ Trim ψ (grid f) := by
  have hs (f : Table n (k+1)) : ∃ S, Consensus i (n+3) (grid f) S := by
    have hh : Missing (Uniform.Search.base i) (n+3) (grid f) (fun _ => true) := by
      rw [hi]; exact missing f
    exact hh.consensus (by rw [hi]; exact (capped_bracket _).calibrated)
  choose S hS using hs
  choose D hD hh using fun f : Table n (k+1) => full_box (regular f)
  refine ⟨S,D,?_,fun f => ⟨hS f,?_,by rw [hD,size],hh f⟩⟩
  · intro f g hfg
    exact disjoint_left.mpr fun ψ hf hg =>
      hfg (unique ((hh _ _).mp hf) ((hh _ _).mp hg))
  exact fun ψ hp => (hh _ _).mpr ((hS f).shorter _ hp)


def Free (E : Finset Word) (f : Table n d) :=
  ∀ ψ, Trim ψ (grid f) → encCNF ψ ∉ E

theorem many (n d : ℕ) (E : Finset Word) :
    ∃ U : Finset (Table n d), 2^(2*n*d) ≤ U.card + E.card ∧ ∀ f ∈ U, Free E f := by
  let U := (univ : Finset (Table n d)).filter (Free E)
  let V := (univ : Finset (Table n d)).filter fun f => ¬Free E f
  have h (f : ↥V) : ∃ ψ, Trim ψ (grid f.val) ∧ encCNF ψ ∈ E := by
    have hn := (mem_filter.mp f.property).2
    unfold Free at hn
    push Not at hn
    exact hn
  choose ψ ht he using h
  let em (f : ↥V) : ↥E := ⟨encCNF (ψ f),he f⟩
  have hi : Function.Injective em := by
    intro f g hfg
    have hh : ψ f = ψ g := encCNF.injective (congrArg Subtype.val hfg)
    exact Subtype.ext (unique (ht f) (hh.symm ▸ ht g))
  have hv : V.card ≤ E.card := by simpa using Fintype.card_le_of_injective em hi
  have hu : U.card + V.card = 2^(2*n*d) := by
    rw [← count,← card_univ]
    exact card_filter_add_card_filter_not (Free E)
  exact ⟨U,by omega,fun _ h => (mem_filter.mp h).2⟩

theorem outside {E : Finset Word} {f : Table n (k+1)} (hf : Free E f)
    (hed : Edits (capped k) G E ((k+1)*(24*n+103))) :
    Outside G E (encCNF (grid f)) := by
  have hm := (missing f).mixed
  have hp := hf _ hm.self
  have hn : encCNF (grid f) ∉ G := fun hx =>
    (missing f).omitted ((hed _ (raw f).le hp).mpr hx)
  obtain ⟨s,t,u,v,w,hg⟩ := hm.has_three (by rw [degree_grid]; omega)
  have ht {B : Clause ℕ} (hB : B.Sublist [u,v,w]) (hl : B.length = 2) :
      Trim (s ++ B::t) (grid f) := by
    rw [hg] at hm ⊢
    exact hm.erase hB hl.ge
  have hy := ht ((List.Sublist.refl _).cons u) rfl
  have hz := ht (((List.Sublist.refl _).cons v).cons_cons u) rfl
  have hs : Deletion.Split (encCNF (grid f)) (encCNF (s ++ [v,w]::t)) (encCNF (s ++ [u,w]::t)) :=
    by rw [hg]; exact canonical _ _ _ _ _
  refine ⟨hp,Or.inr ⟨_,_,hs,hf _ hy,hf _ hz,fun hh => hn (hh.mpr (Or.inl ?_))⟩⟩
  apply (hed _ (hs.1.length.le.trans (raw f).le) (hf _ hy)).mp
  exact accepted hy (by rw [hg]; simp)

def Repairs (F : Set Word) (n k p : ℕ) :=
  ∃ (E : Finset Word) (G : Set Word), E.card ≤ p ∧
    Edits F G E ((k+1)*(24*n+103)) ∧ ∀ f : Table n (k+1), Local G (encCNF (grid f))

theorem repair_iff (n k p : ℕ) : Repairs (capped k) n k p ↔ 2^(2*n*(k+1)) ≤ p := by
  constructor
  · rintro ⟨E,G,he,hed,hlo⟩
    obtain ⟨U,hu,hf⟩ := many n (k+1) E
    have hh : U = ∅ := eq_empty_of_forall_notMem fun f h =>
      detects.mp (outside (hf f h) hed).detect (hlo f)
    rw [hh,card_empty] at hu
    omega
  intro hp
  let E := (univ : Finset (Table n (k+1))).image fun f => encCNF (grid f)
  let G : Set Word := capped k ∪ ↑E
  have he : E.card ≤ p :=
    card_image_le.trans (by rw [card_univ,count]; exact hp)
  have hc : CorrectThrough G k := by
    intro x hx
    refine ⟨?_,fun hs => Or.inl ((capped_through k _ hx).mpr hs)⟩
    rintro (hh|hh)
    · exact (capped_bracket k).2 _ hh
    obtain ⟨f,_,rfl⟩ := mem_image.mp hh
    exact (bright f).sat
  refine ⟨E,G,he,fun x _ hn => ?_,?_⟩
  · exact ⟨Or.inl,fun hh => Or.resolve_right hh hn⟩
  intro f
  apply (hc.boundary (n := n+3) (by rw [decode]; exact regular f) (by rw [decode,size])).mpr
  exact ⟨fun _ => (bright f).sat,fun _ => Or.inr (mem_image.mpr ⟨f,mem_univ _,rfl⟩)⟩

theorem cofinal (k j : ℕ) :
    ∃ i ≥ j, Uniform.Search.base i = capped k ∧
      Bracket (Uniform.Search.base i) ∧ (∀ n, Stable (Uniform.Search.base i) n) ∧
      CorrectThrough (Uniform.Search.base i) k ∧
      ∀ n p, Repairs (Uniform.Search.base i) n k p ↔ 2^(2*n*(k+1)) ≤ p := by
  obtain ⟨i,hi,he⟩ := exists_setOf_pIndexed_eq (capped_poly k) j
  have he : Uniform.Search.base i = capped k := he
  refine ⟨i,hi,he,?_⟩
  rw [he]
  exact ⟨capped_bracket k,capped_stable k,capped_through k,fun n p => repair_iff n k p⟩

end Grid

end QGCT.Consistency.Faces
