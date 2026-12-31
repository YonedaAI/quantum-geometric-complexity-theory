module

public import QGCT.Gap.IsolationWitness

/-!
# Total cost of both orientations

Every normalized vertex needs at least one raw color.
A vertex used with both polarities has a second color,
which will pay for one shared negation during simulation.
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

def colors (A : Finset (Wire n)) (x : Wire n) := A.filter (fun v => normalize v = x)

def extra (A : Finset (Wire n)) (x : Wire n) := (colors A x).card - 1

def fee (A : Finset (Wire n)) (P : Scheme D) := ∑ x ∈ P.all, extra A x

theorem extra_pos (hx : x ∈ A) (hy : y ∈ A) (he : normalize x = normalize y)
    (hn : x ≠ y) : 1 ≤ extra A (normalize x) := by
  have hh : ({x,y} : Finset (Wire n)) ⊆ colors A (normalize x) := by
    intro w hw
    rcases mem_insert.mp hw with rfl|hw
    · exact mem_filter.mpr ⟨hx,rfl⟩
    obtain rfl := mem_singleton.mp hw
    exact mem_filter.mpr ⟨hy,he.symm⟩
  have h := card_le_card hh
  rw [card_pair hn] at h
  unfold extra
  omega

theorem colors_nonempty (T : Diagram D A) (h : ∀ i, source i ∘ shift a ∈ A)
    (hx : x ∈ T.scheme.all) : (colors A x).Nonempty := by
  rcases T.scheme.mem_all.mp hx with hi|hg
  · obtain ⟨i,rfl⟩ := mem_base.mp hi
    exact ⟨_,mem_filter.mpr ⟨h i,source_shift _ _⟩⟩
  obtain ⟨y,z,_,_,_,hs,hc⟩ := T.valid _ hg
  rcases hc with ⟨F,_,u,_,v,_,_,_,hw,he⟩|⟨hh,_⟩
  · exact ⟨_,mem_filter.mpr ⟨hw,he⟩⟩
  exact ⟨_,mem_filter.mpr ⟨hh,normalized_eq hs⟩⟩

theorem fee_le (T : Diagram D A) (h : ∀ i, source i ∘ shift a ∈ A) :
    n + T.scheme.gates.card + fee A T.scheme ≤ A.card := by
  have he : Disjoint (base n) T.scheme.gates :=
    disjoint_left.mpr (fun x hx hg => T.fresh _ hg hx)
  have hc : T.scheme.all.card = n + T.scheme.gates.card := by
    rw [Net.all,card_union_of_disjoint he,base_card]
  rw [← hc,fee]
  have hh : ∑ x ∈ T.scheme.all, (1 + extra A x) = ∑ x ∈ T.scheme.all, (colors A x).card :=
    sum_congr rfl fun x hx => by
      have := card_pos.mpr (colors_nonempty T h hx)
      unfold extra
      omega
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at hh
  unfold colors at hh
  rw [sum_card_fiberwise_eq_card_filter] at hh
  exact hh.le.trans (card_filter_le _ _)

theorem fee_split (A : Finset (Wire n)) (P : Scheme D) :
    fee A P = (∑ x ∈ base n, extra A x) + ∑ x ∈ P.gates, extra A x :=
  sum_union (disjoint_left.mpr (fun _ hx hg => P.fresh _ hg hx))

theorem same_orientation (he : normalize x = normalize y) (hn : x ≠ y) : y = Bool.not ∘ x := by
  have hh : x (ground n) ≠ y (ground n) := by
    intro h
    apply hn
    funext s
    simpa [normalize,h] using congrFun he s
  funext s
  have h := congrFun he s
  simp only [normalize,Function.comp_apply] at h ⊢
  revert h hh
  cases x s <;> cases y s <;> cases x (ground n) <;> cases y (ground n) <;> decide



local notation "bcost" => Cslib.Circuits.Boolean.binaryCost
variable {p' : Program signature n m} {F : Bool → Bool → Bool}

theorem Stock.mono (h : Stock a p x)
    (hp : available interpretation p ⊆ available interpretation p') : Stock a p' x := by
  obtain ⟨y,hy,he⟩ := h
  exact ⟨y,hp hy,he⟩

theorem Stock.flip (h : Stock a p x) :
    ∃ q : Program signature n (k+1), available interpretation p ⊆ available interpretation q ∧
      Stock a q (Bool.not ∘ x) ∧ q.cost bcost = p.cost bcost := by
  obtain ⟨y,hy,rfl⟩ := h
  obtain ⟨q,hq,hw,hc⟩ := Slices.Full.append p .not (fun _ => y) (fun _ => hy)
  exact ⟨q,hq,⟨_,hw,rfl⟩,hc _⟩

theorem Stock.binary (hF : F = Bool.and ∨ F = Bool.or)
    (hx : Stock a p x) (hy : Stock a p y) :
    ∃ q : Program signature n (k+1), available interpretation p ⊆ available interpretation q ∧
      Stock a q (entry F x y) ∧ q.cost bcost = p.cost bcost + 1 := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  rcases hF with rfl|rfl
  · obtain ⟨q,hq,hw,hc⟩ := meet_wire p hu hv
    exact ⟨q,hq,⟨_,hw,rfl⟩,hc _⟩
  obtain ⟨q,hq,hw,hc⟩ := join_wire p hu hv
  exact ⟨q,hq,⟨_,hw,rfl⟩,hc _⟩

end QGCT.Gap.PairTests.Isolation.Certificate
