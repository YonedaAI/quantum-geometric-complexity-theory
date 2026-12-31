module

public import QGCT.Consistency.ThresholdGrid

/-!
# One error forces local failures at unbounded lengths

The noncanonical sign field has an arbitrary suffix that the decoder
ignores. Duplicate one literal with such a suffix, then delete either
copy. The raw deletion relation permits equal children. Thus local
validity at the duplicate identifies the original report and the report
on an arbitrarily long encoding of exactly the same formula.

This works inside an arbitrary raw input, including truncated
delimiters. The only requirement is one decoded literal somewhere.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Duplicate

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix QGCT.Deletion

variable {d p q m n b k j : ℕ} {F G : Set Word} {x y z : Word}

open Cslib.Complexity.UniformDiagonalization

variable {r s t u v w : Word} {a : Term} {i c N : ℕ}


def slots (x : Word) := (formula x).vars.length
def clauses (x : Word) := (formula x).length

def field (a : Term) (z : Word) := delimit (encNat a.1) ++ (a.2::z)
def strip (a : Term) (z : Word) := First.tag (delimit (field a z))
def copy (p : Word) (a : Term) (s z : Word) := p ++ strip a z ++ s

theorem field_decodes (a : Term) (z : Word) : lit (field a z) = a := by
  change (Decoder.nat.decode (undelimit _),Decoder.bool.decode (dropDelimited _)) = a
  rw [field,undelimit_delimit_append,dropDelimited_delimit_append,Decoder.nat.decode_enc]
  rfl

theorem tag_size (z : Word) : (First.tag z).length = 2*z.length := by
  induction z with
  | nil => rfl
  | cons b z ih =>
    change (true::b::First.tag z).length = _
    rw [List.length_cons,List.length_cons,List.length_cons,ih]
    omega

theorem size (p : Word) (a : Term) (s z : Word) :
    (copy p a s z).length = p.length + delta (encNat a.1).length + s.length + 4*z.length := by
  simp only [copy,List.length_append,strip,tag_size,length_delimit,field,List.length_cons,delta]
  omega

theorem inj (p : Word) (a : Term) (s : Word) : Function.Injective (copy p a s) := by
  intro x y h
  have hh := List.append_cancel_left (List.append_cancel_right h)
  have ht (u : Word) : undelimit (First.tag u) = u := by
    simpa using (tag_suffix u []).1
  have h' := congrArg undelimit hh
  rw [strip,strip,ht,ht] at h'
  have h'' := congrArg undelimit h'
  rw [undelimit_delimit,undelimit_delimit] at h''
  exact (List.cons.inj (List.append_cancel_left h'')).2

theorem isolate {P Q : List Word} (h : frames x = P ++ u::Q) :
    ∃ p s : Word, x = p ++ First.tag u ++ s ∧
      ∀ v : Word, v ≠ [] → frames (p ++ First.tag v ++ s) = P ++ v::Q := by
  induction P generalizing x with
  | nil =>
    obtain ⟨_,hu,hq⟩ := unframe h
    obtain ⟨s,hx,hs,hd⟩ := tail_form x
    refine ⟨[],s,by rw [← hu]; exact hx,?_⟩
    intro v hv
    simp only [List.nil_append]
    rw [frames_of_ne_nil (by simp [tag_ne hv]),(tag_suffix _ _).1,
      (tag_suffix _ _).2,hs,hd,hq,List.append_nil]
  | cons y P ih =>
    obtain ⟨_,hy,ht⟩ := unframe h
    have hn : dropDelimited x ≠ [] := by
      intro he
      simp [he] at ht
    obtain ⟨p,s,he,hh⟩ := ih ht
    have hx := (full hn).trans (by rw [hy,he])
    refine ⟨delimit y ++ p,s,by simpa [List.append_assoc] using hx,?_⟩
    intro v hv
    rw [List.append_assoc,List.append_assoc,frames_delimit_append]
    simp [List.append_assoc] at hh ⊢
    exact hh v hv

theorem first_cut (h : x ≠ []) : Cut x (dropDelimited x) := by
  by_cases ht : dropDelimited x = []
  · rw [ht]
    exact ⟨[],x,[],h,by simp,rfl⟩
  exact ⟨[],delimit (undelimit x),_,delimit_ne_nil _,full ht,rfl⟩

theorem some_literal (h : 0 < slots x) :
    ∃ (P Q : Formula) (a : Term) (C : Clause ℕ), formula x = P ++ (a::C)::Q := by
  have hh : (formula x).flatten ≠ [] := by
    rw [slots,CNF.length_vars,← List.length_flatten] at h
    exact List.length_pos_iff.mp h
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ hh
  obtain ⟨C,hc,ht⟩ := List.mem_flatten.mp hv
  obtain ⟨P,Q,hp⟩ := List.mem_iff_append.mp hc
  obtain ⟨a,B,rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem ht)
  exact ⟨P,Q,a,B,hp⟩

structure Copies (x p : Word) (a : Term) (s t : Word) : Prop where
  short : s.length < t.length
  equivalent : ∀ z, formula (copy p a s z) = formula x
  original : ∀ z, Deletion.Split (copy p a t z) x x
  alternate : ∀ z, Deletion.Split (copy p a t z) (copy p a s z) (copy p a s z)


theorem copies (h : 0 < slots x) : ∃ p a s t, Copies x p a s t := by
  obtain ⟨P,Q,a,C,hx⟩ := some_literal h
  have he := hx
  rw [parse] at he
  obtain ⟨A,u,B,hu,hA,hb,hB⟩ := locate he
  obtain ⟨p,s,hp,hs⟩ := isolate hu
  have un : u ≠ [] := by
    rintro rfl
    simp [clause] at hb
  have htail : clause (dropDelimited u) = C := by
    rw [clause,frames_of_ne_nil un,List.map_cons] at hb
    exact (List.cons.inj hb).2
  have bridge (v z : Word) :
      formula (copy p a (First.tag v ++ s) z) = P ++ (a::clause v)::Q := by
    have he : copy p a (First.tag v ++ s) z =
        p ++ First.tag (delimit (field a z) ++ v) ++ s := by
      simp [tag_app,copy,strip,List.append_assoc]
    rw [he,parse,hs _ (by simp),List.map_append,List.map_cons,hA,hB]
    simp only [clause,frames_delimit_append,List.map_cons,field_decodes]
  have h1 (z) : formula (copy p a (First.tag u ++ s) z) = P ++ (a::a::C)::Q := by
    rw [bridge,hb]
  have h2 (z) : formula (copy p a (First.tag (dropDelimited u) ++ s) z) = P ++ (a::C)::Q := by
    rw [bridge,htail]
  have hc := (first_cut un).tagged.after s
  refine ⟨p,a,First.tag (dropDelimited u) ++ s,First.tag u ++ s,
    hc.length,fun z => (h2 z).trans hx.symm,?_,?_⟩
  · intro z
    have hh : Cut (copy p a (First.tag u ++ s) z) x :=
      ⟨p,strip a z,First.tag u ++ s,tag_ne (delimit_ne_nil _),rfl,by rw [← List.append_assoc]; exact hp⟩
    exact ⟨hh,hh,P,Q,a,a,C,h1 z,hx,hx⟩
  intro z
  have hh := hc.before (p ++ strip a z)
  exact ⟨hh,hh,P,Q,a,a,C,h1 z,h2 z,h2 z⟩

theorem split_count (h : Deletion.Split x y z) :
    clauses y = clauses x ∧ clauses z = clauses x ∧ 0 < slots y ∧ 0 < slots z ∧
      slots y + 1 = slots x ∧ slots z + 1 = slots x := by
  obtain ⟨_,_,p,q,a,b,s,hx,hy,hz⟩ := h
  simp only [clauses,slots,hx,hy,hz,CNF.length_vars,List.length_append,List.length_cons,
    List.map_append,List.map_cons,List.sum_append,List.sum_cons]
  simp only [true_and]
  omega

structure Earliest (F : Set Word) (x : Word) : Prop where
  active : 0 < slots x
  wrong : ¬Right F x
  lower : ∀ y, clauses y = clauses x → 0 < slots y → slots y < slots x → Right F y

theorem minimal (h : 0 < slots x) (he : ¬Right F x) :
    ∃ y, clauses y = clauses x ∧ Earliest F y := by
  have hex : ∃ m, ∃ y, clauses y = clauses x ∧ 0 < slots y ∧ ¬Right F y ∧ slots y = m :=
    ⟨_,x,rfl,h,he,rfl⟩
  obtain ⟨y,hc,ha,hw,hm⟩ := Nat.find_spec hex
  refine ⟨y,hc,ha,hw,?_⟩
  intro z hz hp hl
  by_contra hn
  exact hl.not_ge (hm.trans_le (Nat.find_min' hex ⟨z,hz.trans hc,hp,hn,rfl⟩))

theorem Earliest.fails (h : Earliest F x) : Detects F x := by
  rw [detects]
  intro hl
  by_cases ht : Thin x
  · exact h.wrong ((hl.1 ht).trans ht.correct.symm)
  obtain ⟨y,z,hs⟩ := split_exists ht
  obtain ⟨hy,hz,ha,hb,hc,hd⟩ := split_count hs
  have h1 := h.lower y hy ha (by omega)
  have h2 := h.lower z hz hb (by omega)
  exact h.wrong (((hl.2 y z hs).trans (or_congr h1 h2)).trans hs.correct.symm)

theorem Earliest.dichotomy {p : Word} (h : Earliest F x) (H : Copies x p a s t) (z : Word) :
    Detects F (copy p a s z) ∨ Detects F (copy p a t z) := by
  by_cases hl : Local F (copy p a t z)
  swap
  · exact Or.inr (detects.mpr hl)
  have original := (hl.2 _ _ (H.original z)).trans (iff_of_eq (or_self _))
  have alternate := (hl.2 _ _ (H.alternate z)).trans (iff_of_eq (or_self _))
  left
  apply Earliest.fails
  have hs : slots (copy p a s z) = slots x := by rw [slots,slots,H.equivalent]
  have hc : clauses (copy p a s z) = clauses x := by rw [clauses,clauses,H.equivalent]
  refine ⟨hs.symm ▸ h.active,?_,?_⟩
  · intro he
    have hm : copy p a s z ∈ Prefix.sat.language ↔ x ∈ Prefix.sat.language := by
      rw [semantics,semantics,H.equivalent]
    exact h.wrong (((original.symm.trans alternate).trans he).trans hm)
  intro y hy ha ht
  exact h.lower y (hy.trans hc) ha (ht.trans_eq hs)


/-- One fixed clause count, with at least one literal in the entire
decoded formula. Empty clauses may be present. -/
def Active (c : ℕ) (x : Word) := clauses x = c ∧ 0 < slots x

def layer (F : Set Word) (c n : ℕ) : Finset Word :=
  (univ.image fun z : BitString n => List.ofFn z).filter fun x => Active c x ∧ Detects F x

theorem mem_layer : x ∈ layer F c n ↔ x.length = n ∧ Active c x ∧ Detects F x := by
  rw [layer,mem_filter]
  refine and_congr_left fun _ => ?_
  constructor
  · intro h
    obtain ⟨v,_,rfl⟩ := mem_image.mp h
    exact List.length_ofFn
  rintro rfl
  exact mem_image.mpr ⟨x.get,mem_univ _,List.ofFn_get _⟩

theorem Active.lower (h : Active c x) : c ≤ x.length := by
  rw [← h.1,clauses,parse,List.length_map]
  exact Prefix.parts _

theorem Active.children (h : Active c x) (hf : Fails F x y z) :
    Active c y ∧ Active c z := by
  rcases hf with ⟨rfl,rfl,_⟩|⟨hs,_⟩
  · exact ⟨h,h⟩
  obtain ⟨hy,hz,ha,hb,_⟩ := split_count hs
  exact ⟨⟨hy.trans h.1,ha⟩,⟨hz.trans h.1,hb⟩⟩

theorem indexed (h : x ∈ layer (Uniform.Search.base i) c n) :
    ∃ y z : Word, Active c y ∧ Active c z ∧ c ≤ y.length ∧ c ≤ z.length ∧
      y.length ≤ n ∧ z.length ≤ n ∧
      conflict x y z (pIndexed (i,x)) (pIndexed (i,y)) (pIndexed (i,z)) = true := by
  obtain ⟨rfl,hx,he⟩ := mem_layer.mp h
  obtain ⟨y,z,hf⟩ := detected.mp he
  obtain ⟨hy,hz⟩ := hx.children hf
  exact ⟨y,z,hy,hz,hy.lower,hz.lower,hf.lengths.1,hf.lengths.2,
    (conflict_iff (fun w => pIndexed (i,w)) _ _ _).mpr hf⟩

def offset (u : Word) (a : Term) (s : Word) :=
  u.length + delta (encNat a.1).length + s.length

def Burst (F : Set Word) (c : ℕ) :=
  ∃ p q : ℕ, c ≤ p ∧ p < q ∧ ∀ d : ℕ,
    2^d ≤ (layer F c (p+4*d)).card + (layer F c (q+4*d)).card

theorem count (F : Set Word) (d : ℕ) (u : Word) (a : Term) (v : Word)
    (S : Finset (BitString d))
    (ha : ∀ z : Word, Active c (copy u a v z))
    (hh : ∀ z ∈ S, Detects F (copy u a v (List.ofFn z))) :
    S.card ≤ (layer F c (offset u a v + 4*d)).card := by
  apply card_le_card_of_injOn (fun z => copy u a v (List.ofFn z))
  · intro z hz
    exact mem_layer.mpr ⟨by rw [size,List.length_ofFn,offset],ha _,hh _ hz⟩
  exact fun _ _ _ _ he => List.ofFn_injective (inj u a v he)

theorem Earliest.burst (h : Earliest F x) : Burst F (clauses x) := by
  obtain ⟨u,a,s,t,H⟩ := copies h.active
  have ha (z) : Active (clauses x) (copy u a s z) := by
    rw [Active,clauses,clauses,slots,H.equivalent]
    exact ⟨rfl,h.active⟩
  have hb (z) : Active (clauses x) (copy u a t z) := by
    obtain ⟨hx,_,_,_,he,_⟩ := split_count (H.original z)
    exact ⟨hx.symm,by omega⟩
  refine ⟨offset u a s,offset u a t,?_,Nat.add_lt_add_left H.short _,?_⟩
  · simpa [size,offset] using (ha []).lower
  intro d
  let P (z : BitString d) := Detects F (copy u a s (List.ofFn z))
  have h₁ := count F d u a s (univ.filter P) ha (fun _ hz => (mem_filter.mp hz).2)
  have h₂ := count F d u a t (univ.filter fun z => ¬P z) hb
    (fun z hz => (h.dichotomy H _).resolve_left (mem_filter.mp hz).2)
  have hc := Nat.add_le_add h₁ h₂
  rw [card_filter_add_card_filter_not] at hc
  simpa [BitString] using hc

theorem burst (h : Active c x) (he : ¬Right F x) : Burst F c := by
  obtain ⟨y,hy,hy'⟩ := minimal h.2 he
  exact (hy.trans h.1) ▸ hy'.burst


theorem Burst.nonempty (h : Burst F c) (N : ℕ) :
    ∃ n > N, (layer F c n).Nonempty := by
  obtain ⟨p,q,_,hp,hh⟩ := h
  have hu := hh (N+1)
  have hv := Nat.two_pow_pos (N+1)
  by_cases hl : 0 < (layer F c (p+4*(N+1))).card
  · exact ⟨_,by omega,card_pos.mp hl⟩
  exact ⟨q+4*(N+1),by omega,card_pos.mp (by omega)⟩

theorem burst_iff (F : Set Word) (c : ℕ) :
    Burst F c ↔ ∃ x, Active c x ∧ ¬Right F x := by
  constructor
  · intro hb
    obtain ⟨_,_,x,hx⟩ := hb.nonempty 0
    obtain ⟨_,ha,hh⟩ := mem_layer.mp hx
    obtain ⟨y,z,hf⟩ := detected.mp hh
    obtain ⟨hy,hz⟩ := ha.children hf
    by_contra! he
    exact detects.mp ((hf.congr (he _ ha) (he _ hy) (he _ hz)).detect) (correct _)
  rintro ⟨x,ha,he⟩
  exact burst ha he

theorem dichotomy (F : Set Word) (c : ℕ) :
    (∀ n, layer F c n = ∅) ∨ Burst F c := by
  by_cases h : Burst F c
  · exact Or.inr h
  left
  have he := mt (burst_iff F c).mpr h
  push Not at he
  intro n
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨_,ha,hh⟩ := mem_layer.mp hx
  obtain ⟨y,z,hf⟩ := detected.mp hh
  obtain ⟨hy,hz⟩ := ha.children hf
  exact detects.mp ((hf.congr (he _ ha) (he _ hy) (he _ hz)).detect) (correct _)

theorem cofinal (h : YonedaAI.UniformGoal) (hp : F ∈ P encBits) (N : ℕ) :
    ∃ c > N, Burst F c := by
  let s := List.replicate (N+1) false
  obtain ⟨x,_,hx⟩ := wrong_long h (prefix_time s hp) 0
  have hmark := mark_length (marked s x)
  rw [List.length_map,show s.length = N+1 from List.length_replicate] at hmark
  have ha : 0 < slots (header s ++ x) := by
    rw [slots,show s = false::List.replicate N false from List.replicate_succ,
      header,List.append_assoc,block_parse,CNF.length_vars,List.map_cons,List.sum_cons]
    simp [pair]
  refine ⟨_,hmark,burst (x := header s ++ x) ⟨rfl,ha⟩ (fun he => hx ?_)⟩
  exact he.trans (padded _ _)

theorem uniform_iff : YonedaAI.UniformGoal ↔
    ∀ i N, ∃ c > N, Burst (Uniform.Search.base i) c := by
  refine ⟨fun h i => cofinal h (Uniform.Search.base_poly i),?_⟩
  intro h
  rw [uniform_sat]
  intro hp
  obtain ⟨i,hi⟩ := Uniform.Search.exhaustive hp
  obtain ⟨c,_,hc⟩ := h i 0
  obtain ⟨x,_,he⟩ := (burst_iff _ _).mp hc
  exact he (by rw [hi]; rfl)

theorem Burst.windows (h : Burst F c) :
    ∃ C : ℕ, ∀ m : ℕ, ∃ n, m ≤ n ∧ n ≤ m+C ∧ 2^(m/4) ≤ (layer F c n).card := by
  obtain ⟨p,q,_,hp,hh⟩ := h
  refine ⟨q+4,fun m => ?_⟩
  have he := hh (m/4+1)
  rw [pow_succ] at he
  by_cases hl : 2^(m/4) ≤ (layer F c (p+4*(m/4+1))).card
  · exact ⟨_,by omega,by omega,hl⟩
  exact ⟨q+4*(m/4+1),by omega,by omega,by omega⟩

/-- Absence of unbounded local failures at a fixed clause count
determines the answer even on the shortest words in the same class. -/
theorem eventual_iff (F : Set Word) (c : ℕ) :
    (∃ N : ℕ, ∀ x : Word, N < x.length → Active c x → Local F x) ↔
      ∀ x, Active c x → Right F x := by
  constructor
  · rintro ⟨N,h⟩ x hx
    by_contra he
    obtain ⟨n,hn,y,hy⟩ := (burst hx he).nonempty N
    obtain ⟨hm,ha,hh⟩ := mem_layer.mp hy
    exact detects.mp hh (h y (hm.symm ▸ hn) ha)
  intro he
  refine ⟨0,fun x _ hx => ?_⟩
  by_contra hh
  obtain ⟨y,z,hf⟩ := detected.mp (detects.mpr hh)
  obtain ⟨hy,hz⟩ := hx.children hf
  exact detects.mp ((hf.congr (he _ hx) (he _ hy) (he _ hz)).detect) (correct _)

end QGCT.Consistency.Duplicate
