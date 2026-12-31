module

public import QGCT.Consistency.Duplicate

/-!
# Disjoint canonical and raw tests for a single fixed program

Keep a leading unit clause unchanged through the three observations.
One fixed polynomial candidate, restricted to inputs beginning with
a prescribed clause list, is still a polynomial candidate. Above
this prefix the usual exact-three necessity applies. All body
clauses remain nonempty through the subsequent literal deletions,
and every body variable has one common name width of at least two.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Anchor

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix QGCT.Deletion

variable {d p q m n b k j : ℕ} {F G : Set Word} {x y z : Word}

open Cslib.Complexity.UniformDiagonalization

variable {r s t u v w : Word} {a : Term} {i c N : ℕ}

variable {φ ψ ρ A B : Formula} {C D : Clause ℕ}


/-- The fresh-name hypothesis is only about canonical inputs and one
positive leading unit. No cost or stability hypothesis on the suffix. -/
def Fresh (F : Set Word) :=
  ∀ (φ : Formula) (a b : ℕ), a ∉ φ.vars → b ∉ φ.vars →
    (encCNF ([(a,true)]::φ) ∈ F ↔ encCNF ([(b,true)]::φ) ∈ F)

/-- Ignoring the spelling of the same decoded formula is a separate
hypothesis, with no relation between different decoded formulas. -/
def Decoded (F : Set Word) :=
  ∀ x y, formula x = formula y → (x ∈ F ↔ y ∈ F)

theorem sat_decoded : Decoded Prefix.sat.language := by
  intro x y he
  change (x ∈ Prefix.sat.language ↔ y ∈ Prefix.sat.language)
  rw [semantics,semantics,he]

theorem prefix_sat (a : ℕ) (ha : a ∉ φ.vars) :
    encCNF ([(a,true)]::φ) ∈ Prefix.sat.language ↔ encCNF φ ∈ Prefix.sat.language := by
  rw [semantics,semantics,decode,decode]
  constructor
  · rintro ⟨τ,ht⟩
    exact ⟨τ,(Bool.and_eq_true_iff.mp ht).2⟩
  rintro ⟨τ,ht⟩
  let σ := fun v => if v = a then true else τ v
  refine ⟨σ,Bool.and_eq_true_iff.mpr ⟨by simp [σ,Clause.eval,Literal.eval],?_⟩⟩
  refine (CNF.eval_congr (τ := τ) ?_).trans ht
  intro v hv
  exact ite_eq_right (fun he : v = a => ha (he ▸ hv))

theorem sat_fresh : Fresh Prefix.sat.language :=
  fun _ a b ha hb => (prefix_sat a ha).trans (prefix_sat b hb).symm

def Body (n : ℕ) (φ : Formula) :=
  ∀ C ∈ φ, C ≠ [] ∧ C.length ≤ 3 ∧ (C.map Prod.fst).Nodup ∧ Width.Aligned n C

theorem Body.regular (h : Width.Regular n 3 φ) : Body n φ := by
  intro C hc
  obtain ⟨hl,ht⟩ := h _ hc
  exact ⟨List.length_pos_iff.mp (by omega),hl.le,ht⟩

theorem Body.erase (h : Body n (A ++ C::B)) (hd : D.Sublist C) (hne : D ≠ []) :
    Body n (A ++ D::B) := by
  intro E he
  rcases List.mem_append.mp he with ha|hb
  · exact h _ (List.mem_append_left _ ha)
  rcases List.mem_cons.mp hb with rfl|he
  · obtain ⟨_,hl,hn,ha⟩ := h C (by simp)
    exact ⟨hne,hd.length_le.trans hl,(hd.map _).nodup hn,fun _ hv => ha _ (hd.subset hv)⟩
  exact h _ (List.mem_append_right _ (List.mem_cons_of_mem _ he))

theorem Body.width (h : Body n φ) {b : ℕ} (hb : b ∈ φ.vars) : (encNat b).length = n := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
  obtain ⟨C,hc,hv⟩ := List.mem_flatten.mp ha
  exact (h _ hc).2.2.2 _ hv

/-- Both a unit consistency failure and a split failure are allowed.
All three observations use canonical encodings at this stage. -/
structure Seed (F : Set Word) (n : ℕ) (φ ψ ρ : Formula) : Prop where
  high : 2 ≤ n
  parent : Body n φ
  first : Body n ψ
  second : Body n ρ
  fails : Fails F (encCNF φ) (encCNF ψ) (encCNF ρ)

theorem seed_minimal {φ : Formula} (hn : 2 ≤ n) (h : Body n φ) (he : ¬ Right F (encCNF φ)) :
    ∃ A B C, Seed F n A B C := by
  by_cases ht : Thin (encCNF φ)
  · exact ⟨φ,φ,φ,hn,h,h,h,Or.inl ⟨rfl,rfl,ht,fun hh => he (hh.trans ht.correct.symm)⟩⟩
  obtain ⟨_,_,_,_,A,B,a,b,s,hx,_⟩ := split_exists ht
  rw [decode] at hx
  subst φ
  have hs := canonical A B a b s
  have hy := h.erase ((List.Sublist.refl _).cons a) (by simp)
  have hz := h.erase (((List.Sublist.refl s).cons b).cons_cons a) (by simp)
  by_cases h₁ : Right F (encCNF (A ++ (b::s)::B))
  swap
  · exact seed_minimal hn hy h₁
  by_cases h₂ : Right F (encCNF (A ++ (a::s)::B))
  swap
  · exact seed_minimal hn hz h₂
  exact ⟨_,_,_,hn,h,hy,hz,Or.inr ⟨hs,fun hh =>
    he ((hh.trans (or_congr h₁ h₂)).trans hs.correct.symm)⟩⟩
termination_by (encCNF φ).length
decreasing_by
  all_goals rw [decode] at hx; rw [hx]; first | exact hs.1.length | exact hs.2.1.length

def extra (N : ℕ) : Formula := List.replicate N [(1,true)]

def fixed (F : Set Word) (N : ℕ) : Set Word :=
  {x | encCNF ([(0,true)]::extra N) ++ x ∈ F}

theorem fixed_poly (hp : F ∈ P encBits) (N : ℕ) : fixed F N ∈ P encBits := by
  obtain ⟨f,hf,he⟩ := hp
  have hh : ComputableInPolyTime (fun x => encCNF ([(0,true)]::extra N) ++ x)
      encBits encBits := by fun_prop
  exact ⟨_,hf.comp hh,fun x => he _⟩

theorem exists_seed (hg : YonedaAI.UniformGoal) (hp : F ∈ P encBits) (N : ℕ) :
    ∃ n φ ψ ρ, Seed (fixed F N) n φ ψ ρ := by
  obtain ⟨φ,hφ,he⟩ := Width.lower hg (fixed_poly hp N) 1
  exact ⟨_,seed_minimal (by unfold Width.magnify; omega) (Body.regular (Width.raised_regular 1 hφ)) he⟩


def badge (b : ℕ) (z : Word) : Word := delimit (delimit (Duplicate.field (b,true) z))
def lead (N b : ℕ) (z : Word) := badge b z ++ encCNF (extra N)
def tagged (N b : ℕ) (z : Word) (φ : Formula) := lead N b z ++ encCNF φ

theorem badge_read (b : ℕ) (z x : Word) :
    formula (badge b z ++ x) = [(b,true)]::formula x := by
  simp only [badge,parse,frames_delimit_append,List.map_cons]
  have hh (y : Word) : frames (delimit y) = [y] := by simpa using frames_delimit_append y []
  rw [clause,hh,List.map_singleton,Duplicate.field_decodes]

theorem badge_size (b : ℕ) (z : Word) :
    (badge b z).length = 8*(encNat b).length + 11 + 4*z.length := by
  simp only [badge,length_delimit,Duplicate.field,List.length_append,List.length_cons]
  omega

theorem reading (N b : ℕ) (z x : Word) :
    formula (lead N b z ++ x) = ([(b,true)]::extra N) ++ formula x := by
  rw [lead,List.append_assoc,badge_read,Relay.read_prefix,List.cons_append]

theorem parse_tag (N b : ℕ) (z : Word) (φ : Formula) :
    formula (tagged N b z φ) = [(b,true)]::(extra N ++ φ) := by
  rw [tagged,reading,decode,List.cons_append]

theorem canonical_tag (N b : ℕ) (φ : Formula) :
    tagged N b [] φ = encCNF ([(b,true)]::(extra N ++ φ)) := by
  rw [tagged,lead,clause_cons,Catalog.Split.concat,List.append_assoc,code_cons,
    show code [] = [] from rfl,List.append_nil]
  rfl

theorem default_tag (F : Set Word) (N : ℕ) (φ : Formula) :
    encCNF φ ∈ fixed F N ↔ tagged N 0 [] φ ∈ F := by
  rw [canonical_tag,← List.cons_append,Catalog.Split.concat]
  rfl

theorem skip_name (N : ℕ) {b : ℕ} (hb : b ≠ 1) (ht : b ∉ φ.vars) :
    b ∉ (extra N ++ φ : Formula).vars := by
  intro hh
  obtain ⟨a,ha,he⟩ := List.mem_map.mp hh
  obtain ⟨C,hc,hm⟩ := List.mem_flatten.mp ha
  rcases List.mem_append.mp hc with hx|hx
  · have hu := (List.mem_replicate.mp hx).2
    rw [hu,List.mem_singleton] at hm
    exact hb (he.symm.trans (by rw [hm]))
  exact ht (List.mem_map.mpr ⟨a,List.mem_flatten.mpr ⟨C,hx,hm⟩,he⟩)

theorem Body.clear (h : Body n φ) (hn : 2 ≤ n) :
    0 ∉ φ.vars ∧ 1 ∉ φ.vars := by
  constructor
  · intro hx
    have hv : 0 = n := h.width hx
    omega
  intro hx
  have hv : 1 = n := h.width hx
  omega

theorem extra_sat (N : ℕ) (h : 1 ∉ φ.vars) :
    encCNF (extra N ++ φ) ∈ Prefix.sat.language ↔ encCNF φ ∈ Prefix.sat.language := by
  rw [semantics,semantics,decode,decode]
  simp only [CNF.eval_append,Bool.and_eq_true]
  constructor
  · exact fun ⟨τ,_,ht⟩ => ⟨τ,ht⟩
  rintro ⟨τ,hτ⟩
  let σ := fun i : ℕ => if i = 1 then true else τ i
  refine ⟨σ,?_,(CNF.eval_congr (τ := τ) ?_).trans hτ⟩
  · rw [CNF.eval_eq_true_iff]
    intro C hc
    rw [(List.mem_replicate.mp hc).2]
    simp [σ,Clause.eval,Literal.eval]
  intro v hv
  exact ite_eq_right (fun he : v = 1 => h (he ▸ hv))

theorem tag_sat (h : Body n φ) (hn : 2 ≤ n) (N : ℕ) (z : Word)
    (hb : b ≠ 1) (hf : b ∉ φ.vars) :
    tagged N b z φ ∈ Prefix.sat.language ↔ encCNF φ ∈ Prefix.sat.language := by
  have he := sat_decoded (tagged N b z φ) (encCNF ([(b,true)]::(extra N ++ φ)))
    (by rw [parse_tag,decode])
  exact he.trans ((prefix_sat b (skip_name N hb hf)).trans (extra_sat N (h.clear hn).2))

theorem tag_thin (ht : Thin (encCNF φ)) (N b : ℕ) (z : Word) :
    Thin (tagged N b z φ) := by
  intro C hc
  rw [parse_tag] at hc
  rcases List.mem_cons.mp hc with rfl|hh
  · rfl
  rcases List.mem_append.mp hh with hh|hh
  · rw [(List.mem_replicate.mp hh).2]; rfl
  exact ht _ (by rwa [decode])

theorem tag_split (hs : Deletion.Split x y w) (N b : ℕ) (z : Word) :
    Deletion.Split (lead N b z ++ x) (lead N b z ++ y) (lead N b z ++ w) := by
  obtain ⟨hy,hw,A,B,a,c,s,hx,h₁,h₂⟩ := hs
  refine ⟨hy.before _,hw.before _,([(b,true)]::extra N) ++ A,B,a,c,s,?_,?_,?_⟩
  all_goals rw [reading,List.append_assoc]; simp [hx,h₁,h₂]

theorem Seed.carry (H : Seed (fixed F N) n φ ψ ρ) (z : Word)
    (hb : b ≠ 1) (hf : b ∉ φ.vars)
    (hd : ∀ A, Body n A → (tagged N 0 [] A ∈ F ↔ tagged N b z A ∈ F)) :
    Fails F (tagged N b z φ) (tagged N b z ψ) (tagged N b z ρ) := by
  have eq (A) (ha : Body n A) := (default_tag F N A).trans (hd A ha)
  rcases H.fails with ⟨hy,hw,ht,he⟩|⟨hs,he⟩
  · have h₁ := encCNF.injective hy
    have h₂ := encCNF.injective hw
    subst ψ ρ
    have hl := tag_thin ht N b z
    refine Or.inl ⟨rfl,rfl,hl,fun hh => he ?_⟩
    exact ((eq _ H.parent).trans hh).trans
      ((hl.correct.symm.trans (tag_sat H.parent H.high N z hb hf)).trans ht.correct)
  refine Or.inr ⟨tag_split hs _ _ _,fun hh => he ?_⟩
  exact ((eq _ H.parent).trans hh).trans (or_congr (eq _ H.first).symm (eq _ H.second).symm)


/-- Address bits are digits of a genuinely fresh variable. The top
digit is one and the low n digits are zero. -/
def name (n : ℕ) (z : Word) := (List.replicate n false ++ z).foldr Nat.bit 1

theorem digits (n : ℕ) (z : Word) :
    encNat (name n z) = (List.replicate n false ++ z) ++ [true] :=
  Nat.bits_foldr_bit_one _

theorem width (n : ℕ) (z : Word) :
    (encNat (name n z)).length = n + z.length + 1 := by rw [digits]; simp [Nat.add_assoc]

theorem name_inj (n : ℕ) : Function.Injective (name n) := by
  intro x y h
  have hh := congrArg encNat h
  rw [digits,digits] at hh
  exact List.append_cancel_left (List.append_cancel_right hh)

theorem Body.unused (h : Body n φ) (z : Word) : name n z ∉ φ.vars := by
  intro hz
  have hh := h.width hz
  rw [Anchor.width] at hh
  omega

theorem big (hn : 2 ≤ n) (z : Word) : name n z ≠ 1 := by
  intro he
  have hh := width n z
  rw [he,show (encNat 1).length = 1 from rfl] at hh
  omega

def plain (N n : ℕ) (z : Word) := tagged N (name n z) []

def raw (N : ℕ) (z : Word) := tagged N 0 z

theorem canonical_plain (N n : ℕ) (z : Word) (φ : Formula) :
    plain N n z φ = encCNF ([(name n z,true)]::(extra N ++ φ)) :=
  canonical_tag _ _ _

theorem plain_separates (N n : ℕ) (hne : u ≠ v) (A B : Formula) :
    formula (plain N n u A) ≠ formula (plain N n v B) := by
  rw [plain,plain,parse_tag,parse_tag]
  intro he
  have hh := (List.cons.inj (List.cons.inj he).1).1
  exact hne (name_inj n (congrArg Prod.fst hh))

theorem raw_separates (N : ℕ) (hne : u ≠ v) (A B : Formula) :
    raw N u A ≠ raw N v B := by
  intro he
  have hh := congrArg undelimit he
  simp only [raw,tagged,lead,badge,List.append_assoc,undelimit_delimit_append] at hh
  have h := congrArg undelimit hh
  rw [undelimit_delimit,undelimit_delimit] at h
  exact hne (List.cons.inj (List.append_cancel_left h)).2

theorem Seed.canonical (H : Seed (fixed F N) n φ ψ ρ) (hf : Fresh F) (z : Word) :
    Fails F (plain N n z φ) (plain N n z ψ) (plain N n z ρ) := by
  apply H.carry [] (big H.high z) (H.parent.unused z)
  intro A ha
  rw [canonical_tag,canonical_tag]
  exact hf _ _ _ (skip_name _ (by decide) (ha.clear H.high).1)
    (skip_name _ (big H.high z) (ha.unused z))

theorem Seed.opaque (H : Seed (fixed F N) n φ ψ ρ) (hf : Decoded F) (z : Word) :
    Fails F (raw N z φ) (raw N z ψ) (raw N z ρ) := by
  apply H.carry z (by decide) (H.parent.clear H.high).1
  exact fun _ _ => hf _ _ (by rw [parse_tag,parse_tag])

theorem plain_size (N n : ℕ) (z : Word) (A : Formula) :
    (plain N n z A).length = (8*n+19) + 8*z.length + (encCNF (extra N ++ A)).length := by
  rw [plain,tagged,lead,List.length_append,List.length_append,badge_size,width,
    Catalog.Split.concat,List.length_append,List.length_nil]
  omega

theorem raw_size (N : ℕ) (z : Word) (A : Formula) :
    (raw N z A).length = 11 + 4*z.length + (encCNF (extra N ++ A)).length := by
  rw [raw,tagged,lead,List.length_append,List.length_append,badge_size,
    Catalog.Split.concat,List.length_append,show (encNat 0).length = 0 from rfl]
  omega

theorem Seed.same_length (H : Seed F n φ ψ ρ) :
    ψ.length = φ.length ∧ ρ.length = φ.length := by
  rcases H.fails with ⟨hy,hz,_⟩|⟨hs,_⟩
  · rw [encCNF.injective hy,encCNF.injective hz]; exact ⟨rfl,rfl⟩
  obtain ⟨hy,hz,_⟩ := Duplicate.split_count hs
  simp only [Duplicate.clauses,decode] at hy hz
  exact ⟨hy,hz⟩

theorem tag_active (N b : ℕ) (z : Word) (A : Formula) :
    Duplicate.Active (N+1+A.length) (tagged N b z A) := by
  unfold Duplicate.Active Duplicate.clauses Duplicate.slots
  rw [parse_tag,CNF.length_vars,List.map_cons,List.sum_cons]
  simp only [List.length_cons,List.length_append,extra,List.length_replicate,List.length_nil]
  omega

end QGCT.Consistency.Anchor
