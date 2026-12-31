module

public import QGCT.Gap.ExactOrBook

/-!
# Reading the binary vertices of a raw program

Two separate binary producers may compute opposite signs
without any shared inverter. Distinguish such vertices.
A gate with a constant or repeated argument cannot create
a new nonconstant binary vertex.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.ExactOr

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

open Certificate
open QGCT.Masking (shift)
variable {D : BitString n → Prop} {P : Scheme D} {f x y z u v w : Wire n}
  {A : Book n} {G : Finset (Wire n)} {ρ σ : Slice n r}
  {e : Vertex ⊕ Fin r ≃ Fin n} {g : Wire r} {hg : g (ground r) = false}
  {R : BitString r → Prop} {a b : BitString r} {p q : Row} {i j l : Vertex}

variable {Q : Program signature r m} {Q' : Program signature r k}
  {W : Finset (Wire r)} {d c : ℕ} {F : Bool → Bool → Bool}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

def Mark (A : Book n) (z x y : Wire n) :=
  Step (fun _ => False) z x y ∧ Physical A z x y

abbrev Drawing (A : Book n) := Net (base n) (Mark A)

def Drawing.scheme (T : Drawing A) : Scheme (n:=n) (fun _ => False) where
  gates := T.gates
  args := T.args
  rank := T.rank
  fresh := T.fresh
  earlier := T.earlier
  valid := by
    intro z hz
    obtain ⟨x,y,hx,hy,h⟩ := T.valid _ hz
    exact ⟨x,y,hx,hy,h.1⟩

def Made (A : Book n) (S : Pool n) (c : ℕ) :=
  ∃ T : Drawing A, (∀ x ∈ S, Static x ∨ A.tag x ∈ T.all) ∧ T.gates.card ≤ c

theorem proper_arguments (hF : F = Bool.and ∨ F = Bool.or)
    (hz : ¬Static (entry F x y)) (hx : entry F x y ≠ x) (hy : entry F x y ≠ y) :
    ¬ Static x ∧ ¬ Static y ∧ normalize x ≠ normalize y := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨b,rfl⟩
    rcases hF with rfl|rfl <;> cases b
    · exact hz ⟨false,by funext s; simp [entry]⟩
    · exact hy (by funext s; simp [entry])
    · exact hy (by funext s; simp [entry])
    exact hz ⟨true,by funext s; simp [entry]⟩
  · rintro ⟨b,rfl⟩
    rcases hF with rfl|rfl <;> cases b
    · exact hz ⟨false,by funext s; simp [entry]⟩
    · exact hx (by funext s; simp [entry])
    · exact hx (by funext s; simp [entry])
    exact hz ⟨true,by funext s; simp [entry]⟩
  intro he
  by_cases hu : x = y
  · subst y
    rcases hF with rfl|rfl <;> exact hx (by funext s; simp [entry])
  have h := same_orientation he hu
  rw [h] at hz
  rcases hF with rfl|rfl
  · exact hz ⟨false,by funext s; simp [entry]⟩
  exact hz ⟨true,by funext s; simp [entry]⟩

theorem tag_stops (A : Book n) (h : Stops z x) :
    Stops (A.tag z) (A.tag x) := by
  obtain ⟨b,hb⟩ := h
  refine ⟨b ^^ A.twist x,?_⟩
  intro a c ha hc
  simp only [Book.tag,Bool.xor_left_inj] at ha hc ⊢
  exact hb a c ha hc

theorem raw_footprint (A : Book n) (x y : Wire n) (hF : F = Bool.and ∨ F = Bool.or) :
    Step (fun _ => False) (A.tag (entry F x y)) (A.tag x) (A.tag y) := by
  refine ⟨fun h => h.elim,?_,fun _ _ h => h.elim,tag_stops _ ?_,tag_stops _ ?_⟩
  · intro a b hh
    by_contra! he
    simp only [Book.tag,Bool.xor_left_inj] at he
    exact hh (by simp [Book.tag,entry,he.1,he.2])
  all_goals
    rcases hF with rfl|rfl
    · exact ⟨false,by intro a b ha hb; simp [entry,ha,hb]⟩
    exact ⟨true,by intro a b ha hb; simp [entry,ha,hb]⟩

variable {S : Pool n}

theorem Made.binary (h : Made A S c) (hF : F = Bool.and ∨ F = Bool.or)
    (hx : x ∈ S) (hy : y ∈ S) (ha : x ∈ A) (hb : y ∈ A) (hz : entry F x y ∈ A) :
    Made A (insert (entry F x y) S) (c+1) := by
  obtain ⟨T,ht,hc⟩ := h
  by_cases he : Static (entry F x y) ∨ A.tag (entry F x y) ∈ T.all
  · exact ⟨T,fun _ hu => (Set.mem_insert_iff.mp hu).elim
      (fun h => h.symm ▸ he) (ht _),by omega⟩
  have hh : ¬ Static (entry F x y) := fun h => he (Or.inl h)
  have hu (v) (hv : v ∈ S) : entry F x y ≠ v := fun h => he (h.symm ▸ ht v hv)
  obtain ⟨hx',hy',hn⟩ := proper_arguments hF hh (hu x hx) (hu y hy)
  have hne : A.tag x ≠ A.tag y := by
    intro h
    exact hn (by rw [← A.normalize_tag x,← A.normalize_tag y,h])
  have hm : Mark A (A.tag (entry F x y)) (A.tag x) (A.tag y) :=
    ⟨raw_footprint _ _ _ hF,⟨F,hF,x,ha,y,hb,rfl,rfl,hz,rfl⟩⟩
  obtain ⟨U,hu,hk⟩ := T.add_node ((ht x hx).resolve_left hx') ((ht y hy).resolve_left hy')
    hne (fun h => he (Or.inr h)) hm
  refine ⟨U,?_,by omega⟩
  intro u h
  rw [hu]
  rcases Set.mem_insert_iff.mp h with rfl|h
  · exact Or.inr (mem_insert_self _ _)
  exact (ht _ h).imp_right mem_insert_of_mem

end QGCT.Gap.PairTests.Isolation.ExactOr
