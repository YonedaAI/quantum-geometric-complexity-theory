module

public import QGCT.Gap.IsolationCross

/-!
# Pinning a block in a disjunction

The exterior function can be arbitrary and can ignore
some inputs. Every primary forced by its negative set
must be used, so the initial warning signals contribute
no net cost.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {D : BitString n → Prop} {P : Scheme D} {f x y z : Wire n}
  {e : Vertex ⊕ Fin r ≃ Fin n} {R : BitString r → Prop}
  {i j l h : Vertex} {p q : Row} {s t a b : BitString r}

variable {B : First P f e}

variable {g : Wire r}

def joined (e : Vertex ⊕ Fin r ≃ Fin n) (g : Wire r) : Wire n :=
  fun s => seven (left e s) || g (right e s)

def Negative (g : Wire r) (a : BitString r) := g a = false

@[simp] theorem joined_eq (e : Vertex ⊕ Fin r ≃ Fin n) (g : Wire r) (p : Row) (a : BitString r) :
    joined e g (install e p a) = (seven p || g a) := by simp [joined]

theorem joined_shows (e : Vertex ⊕ Fin r ≃ Fin n) (hg : g (ground r) = false) :
    Shows e (Negative g) (joined e g) := by
  refine ⟨hg,?_⟩
  intro a ha p
  rw [joined_eq,show g a = false from ha,Bool.or_false]

def cofactor (e : Vertex ⊕ Fin r ≃ Fin n) (g : Wire r) (hg : g (ground r) = false)
    (p : Row) : Slice n r where
  map := install e p
  dark := Negative g
  zero := hg
  free j := e (.inr j)
  inputs := by
    intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    cases j with
    | inl j => exact Or.inl ⟨p j,by simp⟩
    | inr j => exact Or.inr ⟨j,rfl,by simp⟩

theorem cold_total (ρ : Slice n r) (P : Scheme D) :
    (∑ x ∈ coldSet ρ P, P.degree x) + (∑ z ∈ P.gates, toll ρ P z) + losses ρ P =
      P.gates.card + (P.gates.filter ρ.Cold).card := by
  have hs := sum_congr (s₁:=P.gates) (s₂:=P.gates) rfl (fun z hz => gate_charge ρ hz)
  rw [sum_add_distrib,sum_add_distrib,← card_filter,← Net.sum_degrees] at hs
  change _ + (P.gates.filter ρ.Live).card + _ = _ at hs
  have hl : liveSet ρ P = P.all.filter (fun x => ¬ ρ.Cold x) := by
    ext x; simp [liveSet,Slice.Live]
  have hd : (∑ x ∈ coldSet ρ P, P.degree x) + (∑ x ∈ liveSet ρ P, P.degree x)
      = P.gates.card * 2 := by
    rw [hl,← Net.total_degrees]
    exact sum_filter_add_sum_filter_not P.all ρ.Cold P.degree
  have hn : (P.gates.filter ρ.Live).card + (P.gates.filter ρ.Cold).card = P.gates.card := by
    rw [add_comm,show P.gates.filter ρ.Live = P.gates.filter (fun x => ¬ ρ.Cold x) from by
      ext x; simp [Slice.Live]]
    exact card_filter_add_card_filter_not ρ.Cold
  unfold losses
  omega

def hiddenInputs (e : Vertex ⊕ Fin r ≃ Fin n) (ρ : Slice n r) :=
  ρ.hidden.image (fun j => source (e (.inr j)))

theorem hidden_count (e : Vertex ⊕ Fin r ≃ Fin n) (ρ : Slice n r) :
    (hiddenInputs e ρ).card = ρ.hidden.card :=
  card_image_of_injective _ (fun _ _ h => Sum.inr.inj (e.injective (injective h)))

theorem hidden_disjoint (e : Vertex ⊕ Fin r ≃ Fin n) (ρ : Slice n r) :
    Disjoint (letters e) (hiddenInputs e ρ) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,h⟩ := mem_image.mp hy
  cases e.injective (injective h)

theorem hidden_users (hg : g (ground r) = false) (ht : P.Trimmed (joined e g))
    (hx : x ∈ hiddenInputs e (cofactor e g hg p)) :
    (P.users x).Nonempty := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have hh := (mem_filter.mp hi).2
  have hu : g (point i) = true := Bool.eq_true_of_not_eq_false (fun he => by
    have h := hh _ he
    simp [point] at h)
  have hs : Along (e (.inr i)) (install e (ground 7) (point i)) (install e (ground 7) (ground r)) := by
    intro j
    obtain ⟨v,rfl⟩ := e.surjective j
    cases v <;> simp [point,ground]
  have he : joined e g (install e (ground 7) (point i)) ≠
      joined e g (install e (ground 7) (ground r)) := by
    rw [joined_eq,joined_eq,hu,hg,show seven (ground 7) = false from seven_zero]
    decide
  have h := joined_shows e hg
  have hg' := (P.mem_all.mp ht.output).resolve_left (by
    intro hb
    obtain ⟨j,hj⟩ := mem_base.mp hb
    obtain ⟨a,b,ha,hb⟩ := h.witness 3
    have hu := ha j (by rw [← hj] at hb; exact hb)
    have hv := hs j (by rw [← hj] at he; exact he)
    cases e.injective (hu.symm.trans hv))
  let a := install e (ground 7) (point i)
  let b := install e (ground 7) (ground r)
  let T := P.gates.filter (fun w => w a ≠ w b)
  obtain ⟨w,hw,hm⟩ := T.exists_min_image P.rank ⟨_,mem_filter.mpr ⟨hg',he⟩⟩
  obtain ⟨hw,hh⟩ := mem_filter.mp hw
  obtain ⟨v,hv,hd⟩ := (changes (P:=P) hs).gate _ hw hh
  have hp := (P.mem_all.mp (P.source hw hv)).resolve_right
    (fun hg => (P.lower hw hv).not_ge (hm _ (mem_filter.mpr ⟨hg,hd⟩)))
  exact ⟨w,Net.mem_users.mpr ⟨hw,(changes (P:=P) hs).input _ hp hd ▸ hv⟩⟩


theorem cofactor_charge (hg : g (ground r) = false) (ht : P.Trimmed (joined e g))
    (p : Row) :
    let ρ := cofactor e g hg p
    ρ.hidden.card + (∑ z ∈ P.gates, toll ρ P z) + 6 +
      (∑ x ∈ coldSet ρ P, P.excess x) + losses ρ P ≤ P.gates.card := by
  let ρ := cofactor e g hg p
  let I := letters e ∪ hiddenInputs e ρ
  have hi : I ⊆ base n := by
    apply union_subset (letter_base e)
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact mem_base.mpr ⟨_,rfl⟩
  have hc : ∀ x ∈ I, ρ.Cold x := by
    intro x hx a ha
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      simp [source,ρ,cofactor]
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    have hh := (mem_filter.mp hj).2 a ha
    simpa [source,ρ,cofactor,ground] using hh
  let V := I ∪ P.gates.filter ρ.Cold
  have hv : V ⊆ coldSet ρ P := by
    intro x hx
    rcases mem_union.mp hx with ha|hg
    · exact mem_filter.mpr ⟨P.inp (hi ha),hc _ ha⟩
    exact mem_filter.mpr ((mem_filter.mp hg).imp_left (fun hz => P.node hz))
  have hw (x) (hx : x ∈ V) (hn : x ≠ joined e g) : (P.users x).Nonempty := by
    rcases mem_union.mp hx with h|h
    · rcases mem_union.mp h with h|h
      · exact letter_user ht (joined_shows e hg) (mem_union_left _ h) hn
      exact hidden_users hg ht h
    exact letter_user ht (joined_shows e hg) (mem_union_right _ (mem_filter.mp h).1) hn
  have hd : Disjoint I (P.gates.filter ρ.Cold) :=
    disjoint_left.mpr (fun _ hx hg => P.fresh _ (mem_filter.mp hg).1 (hi hx))
  have hh := degree_budget P _ _ _ hv hw
  have he : V.card = 7 + ρ.hidden.card + (P.gates.filter ρ.Cold).card := by
    rw [show V = I ∪ P.gates.filter ρ.Cold from rfl,card_union_of_disjoint hd]
    unfold I
    rw [card_union_of_disjoint (hidden_disjoint e ρ),letter_count,hidden_count]
  have hu := cold_total ρ P
  change ρ.hidden.card + (∑ z ∈ P.gates, toll ρ P z) + 6 +
    (∑ x ∈ coldSet ρ P, P.excess x) + losses ρ P ≤ P.gates.card
  omega

theorem cofactor_compression (hg : g (ground r) = false) (ha : ∃ a, g a = true)
    (ht : P.Trimmed (joined e g)) (hp : seven p = false) :
    let ρ := cofactor e g hg p
    ∃ Q : Scheme (n:=r) (fun _ => False), Q.Trimmed g ∧
      Q.gates.card + 7 + (∑ x ∈ coldSet ρ P, P.excess x) + losses ρ P ≤ P.gates.card := by
  let ρ := cofactor e g hg p
  have hh : joined e g ∘ ρ.map = g := by funext a; simp [ρ,cofactor,hp]
  have hd (s) (hs : ρ.dark s) : joined e g (ρ.map s) = false := (congrFun hh s).trans hs
  obtain ⟨a,ha⟩ := ha
  obtain ⟨u,hu,Q,hQ,hb⟩ := detector ρ ht hd ⟨a,(congrFun hh a).trans ha⟩
  rw [hh] at hu
  have he := Fits.exact (u:=g) hu
  subst u
  have hs := cofactor_charge hg ht p
  dsimp only at hs ⊢
  exact ⟨Q,hQ,by unfold ρ at hb; omega⟩

end QGCT.Gap.PairTests.Isolation
