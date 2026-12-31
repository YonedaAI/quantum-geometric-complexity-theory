module

public import QGCT.Gap.IsolationJoined
public import QGCT.Gap.IsolationRepeat

/-!
# Realizing normalized networks by actual Boolean programs

A binary truth table with a controlling value on the
first input is an AND between two unary functions, up
to a free output sign. This gives a converse compiler
preserving binary gate count.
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

local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

variable {p₀ : Program signature n k}

theorem unary_free (p : Program signature n k) (hx : x ∈ available interpretation p)
    (F : Bool → Bool) :
    ∃ m, ∃ q : Program signature n m, available interpretation p ⊆ available interpretation q ∧
      F ∘ x ∈ available interpretation q ∧ q.cost bcost = p.cost bcost := by
  have hh : (∃ c, ∀ b, F b = c) ∨ F = id ∨ F = Bool.not := by
    cases h₀ : F false <;> cases h₁ : F true
    · exact Or.inl ⟨false,by intro b; cases b <;> assumption⟩
    · exact Or.inr (Or.inl (by funext b; cases b <;> assumption))
    · exact Or.inr (Or.inr (by funext b; cases b <;> assumption))
    exact Or.inl ⟨true,by intro b; cases b <;> assumption⟩
  rcases hh with ⟨c,hc⟩|rfl|rfl
  · obtain ⟨q,hq,ha,hb,_⟩ := append_static p c
    exact ⟨_,q,hq,by rw [show F ∘ x = fun _ => c from funext (fun a => hc (x a))]; exact ha,hb⟩
  · exact ⟨_,p,Set.Subset.rfl,hx,rfl⟩
  obtain ⟨q,hq,ha,hb⟩ := Slices.Full.append p .not (fun _ => x) (fun _ => hx)
  exact ⟨_,q,hq,ha,hb _⟩

theorem table_identity (F : Bool → Bool → Bool) (α c : Bool) (h : ∀ b, F α b = c)
    (a b : Bool) : F a b = (((a ^^ α) && (F (!α) b ^^ c)) ^^ c) := by
  by_cases he : a = α
  · simp [he,h]
  have ha : a = !α := by revert he; cases a <;> cases α <;> decide
  rw [ha]
  cases α <;> cases c <;> simp

theorem binary_step (p : Program signature n k) (hx : x ∈ available interpretation p)
    (hy : y ∈ available interpretation p) (h : Step D z x y) :
    ∃ m, ∃ q : Program signature n m, available interpretation p ⊆ available interpretation q ∧
      z ∈ available interpretation q ∧ q.cost bcost = p.cost bcost + 1 := by
  obtain ⟨F,hF,α,c,hc⟩ := table h
  obtain ⟨_,p₁,h₁,hu,hc₁⟩ := unary_free p hx (fun b => b ^^ α)
  obtain ⟨_,p₂,h₂,hv,hc₂⟩ := unary_free p₁ (h₁ hy) (fun b => F (!α) b ^^ c)
  obtain ⟨p₃,h₃,hw,hc₃⟩ := meet_wire p₂ (h₂ hu) hv
  obtain ⟨_,q,h₄,hz,hc₄⟩ := unary_free p₃ hw (fun b => b ^^ c)
  refine ⟨_,q,((h₁.trans h₂).trans h₃).trans h₄,?_,by rw [hc₄,hc₃,hc₂,hc₁]; rfl⟩
  have he : z = (fun a => (((x a ^^ α) && (F (!α) (y a) ^^ c)) ^^ c)) :=
    funext (fun a => (hF a).symm.trans (table_identity F α c hc (x a) (y a)))
  rw [he]
  exact hz

theorem compile_closed (P : Scheme D) {G : Finset (Wire n)} (h : G ⊆ P.gates)
    (hc : ∀ z ∈ G, ∀ w ∈ P.args z, w ∈ base n ∪ G) :
    ∃ k, ∃ p : Program signature n k, (∀ x ∈ base n ∪ G, x ∈ available interpretation p) ∧
      p.cost bcost = G.card := by
  induction G using Finset.strongInductionOn with
  | _ G ih =>
    rcases G.eq_empty_or_nonempty with rfl|he
    · refine ⟨0,.empty,?_,rfl⟩
      intro x hx
      rw [union_empty] at hx
      obtain ⟨i,rfl⟩ := mem_base.mp hx
      exact ⟨.input i,rfl⟩
    obtain ⟨z,hz,hm⟩ := G.exists_max_image P.rank he
    have hh (x) (hx : x ∈ G) (w) (hw : w ∈ P.args x) : w ∈ base n ∪ G.erase z := by
      have hn : w ≠ z := fun he => (P.lower (h hx) hw).not_ge
        ((hm _ hx).trans (congrArg P.rank he.symm).le)
      exact mem_union.mpr ((mem_union.mp (hc _ hx _ hw)).imp_right
        (fun ha => mem_erase.mpr ⟨hn,ha⟩))
    obtain ⟨k,p,hp,hb⟩ := ih (G.erase z) (erase_ssubset hz) ((erase_subset _ _).trans h)
      (fun x hx => hh x (mem_erase.mp hx).2)
    obtain ⟨x,y,_,ha,hs⟩ := P.valid _ (h hz)
    obtain ⟨j,q,hq,hw,hc'⟩ := binary_step p
      (hp x (hh _ hz x (by simp [ha]))) (hp y (hh _ hz y (by simp [ha]))) hs
    refine ⟨j,q,?_,by rw [hc',hb,card_erase_add_one hz]⟩
    intro v hv
    by_cases hn : v = z
    · exact hn.symm ▸ hw
    exact hq (hp _ (mem_union.mpr ((mem_union.mp hv).imp_right
      (fun ha => mem_erase.mpr ⟨hn,ha⟩))))

theorem compile (ht : P.Trimmed f) :
    ∃ k, ∃ p : Program signature n k, f ∈ available interpretation p ∧
      p.cost bcost = P.gates.card := by
  obtain ⟨k,p,hp,hb⟩ := compile_closed P Finset.Subset.rfl (fun _ hz _ hw => P.source hz hw)
  exact ⟨k,p,hp _ ht.output,hb⟩

theorem present (hf : f (ground n) = false) (ha : ∃ s, f s = true)
    (hp : f ∈ available interpretation p₀) :
    ∃ Q : Scheme (n:=n) (fun _ => False), Q.Trimmed f ∧ Q.gates.card ≤ p₀.cost bcost := by
  obtain ⟨Q,hQ,hb⟩ := record p₀ (vacuous p₀)
  have hh := hQ _ hp
  rw [Seen,normalized_eq hf] at hh
  obtain ⟨s,hs⟩ := ha
  have hu := hh.resolve_left (fun he => by simp [he] at hs)
  obtain ⟨P,hP,hc⟩ := Q.trim hu
  rw [show binaryCost = bcost by funext o; cases o <;> rfl] at hb
  exact ⟨P,hP,hc.trans hb⟩

end QGCT.Gap.PairTests.Isolation
