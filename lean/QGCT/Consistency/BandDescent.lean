module

public import QGCT.Consistency.Bands

/-!
# A first wrong canonical deletion with no overlap of variables

All clauses survive and no new literal is introduced. In the one-point
case all observations are on the same unit formula. In the split case
the two children are distinct, correct and obtained by cutting two
adjacent intervals of equal length at the indicated offset.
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


/-- All clauses are nonempty and have width at most three with no repeated variable. -/
structure Clean (m c i : ℕ) (x : Word) : Prop where
  encoded : encCNF (formula x) = x
  proper : 0 < c
  count : (formula x).length = c
  shape : Body (N m) (formula x)
  names : Uses m i (formula x)

theorem clean (hp : 0 < c) (hc : φ.length = c) (h : Body (N m) φ) (hu : Uses m i φ) :
    Clean m c i (encCNF φ) := by
  exact ⟨by rw [decode],hp,by rwa [decode],by rwa [decode],by rwa [decode]⟩

theorem Clean.visible (h : Clean m c i x) : ∃ a, a ∈ (formula x).vars := by
  obtain ⟨C,hc⟩ := List.exists_mem_of_ne_nil _
    (List.length_pos_iff.mp (h.count.symm ▸ h.proper))
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ (h.shape _ hc).1
  exact ⟨_,List.mem_map.mpr ⟨a,List.mem_flatten.mpr ⟨C,hc,ha⟩,rfl⟩⟩

theorem Clean.large (h : Clean m c i x) : N m ≤ x.length := by
  obtain ⟨a,ha⟩ := h.visible
  obtain ⟨u,hu,he⟩ := List.mem_map.mp ha
  obtain ⟨C,hc,hv⟩ := List.mem_flatten.mp hu
  have hb := name_bound hc hv
  rwa [h.encoded,(h.shape _ hc).2.2.2 _ hv] at hb

theorem Clean.disjoint (h : Clean m c i x) (g : Clean m c j y) (hne : i ≠ j) :
    List.Disjoint (formula x).vars (formula y).vars :=
  fun _ hx hy => hne (owner (h.names.lookup hx) (g.names.lookup hy))

theorem Clean.separates (h : Clean m c i x) (g : Clean m c j y) (hne : i ≠ j) :
    formula x ≠ formula y := by
  intro he
  obtain ⟨a,ha⟩ := h.visible
  exact h.disjoint g hne ha (by rw [← he]; exact ha)

def At (p r : ℕ) (x y z : Word) :=
  ∃ a b c t : Word, a.length = p ∧ b.length = r ∧ c.length = r ∧ b ≠ c ∧
    x = a ++ b ++ c ++ t ∧ y = a ++ c ++ t ∧ z = a ++ b ++ t

theorem At.adjacent (h : At p r x y z) : Adjacent r x y z := by
  obtain ⟨a,b,c,t,_,hh⟩ := h
  exact ⟨a,b,c,t,hh⟩

theorem At.offset (h : At p r x y z) : p + 2*r ≤ x.length := by
  obtain ⟨a,b,c,t,hp,hb,hc,_,rfl,_⟩ := h
  simp only [List.length_append]
  omega

theorem cuts (h : Body n (A ++ (u::v::C)::B)) :
    At (encCNF A).length (delta n) (encCNF (A ++ (u::v::C)::B))
      (encCNF (A ++ (v::C)::B)) (encCNF (A ++ (u::C)::B)) ∧
    encCNF (A ++ (v::C)::B) ≠ encCNF (A ++ (u::C)::B) := by
  obtain ⟨_,_,hd,ha⟩ := h (u::v::C) (by simp)
  have hn := distinct A B C (show u ≠ v by intro he; simp [he] at hd)
  refine ⟨⟨encCNF A,unitWord u,unitWord v,delimit (code C) ++ encCNF B,
    rfl,by rw [unitWord_length,ha u List.mem_cons_self],
    by rw [unitWord_length,ha v (by simp)],?_,?_,?_,?_⟩,hn⟩
  · intro he
    exact hn (by simp only [Catalog.Split.concat,clause_cons,cons_delimit,he])
  all_goals simp only [Catalog.Split.concat,clause_cons,cons_delimit,List.append_assoc]

structure Fault (F : Set Word) (m c i p : ℕ) (branch : Bool) (x y z : Word) : Prop where
  parent : Clean m c i x
  first : Clean m c i y
  second : Clean m c i z
  error : ¬Right F x
  failed : Fails F x y z
  terminal : branch = false → p = 0 ∧ Thin x ∧ y = x ∧ z = x
  genuine : branch = true → Deletion.Split x y z ∧ At p (delta (N m)) x y z ∧
    y ≠ z ∧ Right F y ∧ Right F z

variable {branch : Bool}

theorem Fault.offset (h : Fault F m c i p branch x y z) : p ≤ x.length := by
  cases branch
  · rw [(h.terminal rfl).1]; exact Nat.zero_le _
  have hh := (h.genuine rfl).2.1.offset
  omega

theorem Fault.lengths (h : Fault F m c i p branch x y z) :
    y.length = z.length ∧ y.length + (if branch then delta (N m) else 0) = x.length := by
  cases branch
  · obtain ⟨_,_,rfl,rfl⟩ := h.terminal rfl
    simp
  have hh := (h.genuine rfl).2.1.adjacent.lengths
  exact ⟨hh.1,hh.2.1⟩

theorem Fault.all (h : Fault F m c i p branch x y z) {a : Word}
    (ha : a ∈ [x,y,z]) : Clean m c i a := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact h.parent
  · exact h.first
  exact h.second

theorem descend_owned {φ : Formula} (hp : 0 < c) (hc : φ.length = c) (h : Body (N m) φ)
    (hu : Uses m i φ) (he : ¬Right F (encCNF φ)) :
    ∃ p branch x y z, x.length ≤ (encCNF φ).length ∧ Fault F m c i p branch x y z := by
  have hx := clean hp hc h hu
  by_cases ht : Thin (encCNF φ)
  · exact ⟨0,false,_,_,_,le_rfl,hx,hx,hx,he,
      Or.inl ⟨rfl,rfl,ht,fun hh => he (hh.trans ht.correct.symm)⟩,
      fun _ => ⟨rfl,ht,rfl,rfl⟩,by simp⟩
  obtain ⟨_,_,_,_,A,B,a,b,s,hφ,_⟩ := split_exists ht
  rw [decode] at hφ
  subst φ
  have hs := canonical A B a b s
  have h1 : (b::s).Sublist (a::b::s) := (List.Sublist.refl _).cons a
  have h2 : (a::s).Sublist (a::b::s) := ((List.Sublist.refl _).cons b).cons_cons a
  have hv := h.erase h1 (by simp)
  have hw := h.erase h2 (by simp)
  have h₁ : (A ++ (b::s)::B).length = c := by simpa using hc
  have h₂ : (A ++ (a::s)::B).length = c := by simpa using hc
  by_cases hy : Right F (encCNF (A ++ (b::s)::B))
  swap
  · obtain ⟨p,r,x,y,z,hl,hf⟩ := descend_owned hp h₁ hv (hu.erase h1) hy
    exact ⟨p,r,x,y,z,hl.trans hs.1.length.le,hf⟩
  by_cases hz : Right F (encCNF (A ++ (a::s)::B))
  swap
  · obtain ⟨p,r,x,y,z,hl,hf⟩ := descend_owned hp h₂ hw (hu.erase h2) hz
    exact ⟨p,r,x,y,z,hl.trans hs.2.1.length.le,hf⟩
  obtain ⟨ha,hd⟩ := cuts h
  exact ⟨_,true,_,_,_,le_rfl,hx,clean hp h₁ hv (hu.erase h1),clean hp h₂ hw (hu.erase h2),he,
    Or.inr ⟨hs,fun hh => he ((hh.trans (or_congr hy hz)).trans hs.correct.symm)⟩,
    by simp,fun _ => ⟨hs,ha,hd,hy,hz⟩⟩
termination_by (encCNF φ).length
decreasing_by
  all_goals rw [decode] at hφ; rw [hφ]; first | exact hs.1.length | exact hs.2.1.length

end QGCT.Consistency.Bands