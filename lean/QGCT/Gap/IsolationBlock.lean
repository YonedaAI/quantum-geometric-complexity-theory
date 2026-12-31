module

public import QGCT.Gap.DirectSum

/-!
# One observed block in an arbitrary environment

Display seven on a distinguished block, for every outside
assignment from a specified class containing zero. The
other input wires may play any role in the program.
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

def install (e : Vertex ⊕ Fin r ≃ Fin n) (p : Row) (a : BitString r) : BitString n :=
  fun u => Sum.elim p a (e.symm u)

def left (e : Vertex ⊕ Fin r ≃ Fin n) (x : BitString n) : Row :=
  fun i => x (e (.inl i))

def right (e : Vertex ⊕ Fin r ≃ Fin n) (x : BitString n) : BitString r :=
  fun j => x (e (.inr j))

@[simp] theorem install_left (e : Vertex ⊕ Fin r ≃ Fin n) (p : Row) (a : BitString r)
    (i : Vertex) : install e p a (e (.inl i)) = p i := by simp [install]

@[simp] theorem install_right (e : Vertex ⊕ Fin r ≃ Fin n) (p : Row) (a : BitString r)
    (i : Fin r) : install e p a (e (.inr i)) = a i := by simp [install]

@[simp] theorem install_ground (e : Vertex ⊕ Fin r ≃ Fin n) :
    install e (ground 7) (ground r) = ground n := by
  funext i
  obtain ⟨l,rfl⟩ := e.surjective i
  cases l <;> simp [ground]

@[simp] theorem left_install (e : Vertex ⊕ Fin r ≃ Fin n) (p : Row) (a : BitString r) :
    left e (install e p a) = p := by funext i; simp [left]

@[simp] theorem right_install (e : Vertex ⊕ Fin r ≃ Fin n) (p : Row) (a : BitString r) :
    right e (install e p a) = a := by funext i; simp [right]

theorem install_along (e : Vertex ⊕ Fin r ≃ Fin n) (a : BitString r) (hp : Along i p q) :
    Along (e (.inl i)) (install e p a) (install e q a) := by
  intro l
  obtain ⟨u,rfl⟩ := e.surjective l
  cases u with
  | inl j => simp; exact hp j
  | inr j => simp

theorem install_either (e : Vertex ⊕ Fin r ≃ Fin n) (a : BitString r)
    (hp : ∀ l, p l ≠ q l → l = i ∨ l = j) :
    ∀ l, install e p a l ≠ install e q a l → l = e (.inl i) ∨ l = e (.inl j) := by
  intro l
  obtain ⟨u,rfl⟩ := e.surjective l
  cases u with
  | inl k => simp; exact hp k
  | inr k => simp

structure Shows (e : Vertex ⊕ Fin r ≃ Fin n) (R : BitString r → Prop) (f : Wire n) : Prop where
  starting : R (PairTests.ground r)
  eq : ∀ a, R a → ∀ p, f (install e p a) = seven p

theorem Shows.zero (h : Shows e R f) : f (ground n) = false := by
  rw [← install_ground e,h.eq _ h.starting]
  exact seven_zero

theorem base_pair (i j : Vertex) : Along i (line i j) (point j) := by
  rw [lines_reverse,← raise_point]
  exact Along.symm (raise_only _ _)

theorem Shows.witness (h : Shows e R f) (i : Vertex) :
    ∃ a b, Along (e (.inl i)) a b ∧ f a ≠ f b := by
  obtain ⟨j,hj,_⟩ := escaping_neighbor i i
  refine ⟨_,_,install_along e (ground r) (base_pair i j),?_⟩
  exact (ne_of_eq_of_ne (h.eq _ h.starting _)
    (ne_of_eq_of_ne hj (ne_of_ne_of_eq (by decide : true ≠ false)
      ((h.eq _ h.starting _).trans (seven_unit j)).symm)))

theorem Shows.users (h : Shows e R f) (ht : P.Trimmed f) (i : Vertex) :
    (P.users (source (e (.inl i)))).Nonempty := by
  obtain ⟨a,b,ha,hb⟩ := h.witness i
  have hg := (P.mem_all.mp ht.output).resolve_left (by
    intro hf
    obtain ⟨j,rfl⟩ := mem_base.mp hf
    obtain rfl := ha j hb
    have hh := h.eq _ h.starting (point i)
    change install e (point i) (ground r) (e (.inl i)) = seven (point i) at hh
    rw [install_left,show seven (point i) = false from seven_unit i] at hh
    simp [point] at hh)
  let T := P.gates.filter (fun w => w a ≠ w b)
  obtain ⟨w,hw,hm⟩ := T.exists_min_image P.rank ⟨f,mem_filter.mpr ⟨hg,hb⟩⟩
  obtain ⟨hw,hh⟩ := mem_filter.mp hw
  obtain ⟨v,hv,hd⟩ := (changes (P:=P) ha).gate _ hw hh
  have hu := (P.mem_all.mp (P.source hw hv)).resolve_right
    (fun hg => (P.lower hw hv).not_ge (hm _ (mem_filter.mpr ⟨hg,hd⟩)))
  exact ⟨w,Net.mem_users.mpr ⟨hw,(changes (P:=P) ha).input _ hu hd ▸ hv⟩⟩

structure First (P : Scheme D) (f : Wire n) (e : Vertex ⊕ Fin r ≃ Fin n) where
  node : Vertex → Wire n
  path : ∀ i, Trail P (e (.inl i)) (node i)
  terminal : ∀ i, node i ∈ P.forks ∨ node i = f
  used : ∀ i, node i ≠ f → (P.users (node i)).Nonempty


theorem first_exists (h : Shows e R f) (ht : P.Trimmed f) : Nonempty (First P f e) := by
  have has (i : Vertex) (x : Wire n) (hx : x ∈ P.all) (hc : Trail P (e (.inl i)) x)
      (hn : x ≠ f) : (P.users x).Nonempty := by
    rcases P.mem_all.mp hx with hi|hg
    · exact hc.primary hi ▸ h.users ht i
    obtain ⟨w,hw,hx⟩ := ht.used _ hg hn
    exact ⟨w,Net.mem_users.mpr ⟨hw,hx⟩⟩
  have hh (i : Vertex) : ∃ x, Trail P (e (.inl i)) x ∧ (x ∈ P.forks ∨ x = f) ∧
      (x ≠ f → (P.users x).Nonempty) := by
    let T := P.all.filter (Trail P (e (.inl i)))
    obtain ⟨x,hx,hm⟩ := T.exists_max_image P.rank
      ⟨_,mem_filter.mpr ⟨P.inp (mem_base.mpr ⟨_,rfl⟩),Trail.start⟩⟩
    obtain ⟨hw,hc⟩ := mem_filter.mp hx
    refine ⟨x,hc,?_,has i x hw hc⟩
    by_contra! hn
    obtain ⟨y,hy⟩ := has i x hw hc hn.2
    have hu := Net.unique_of_not_fork hy hn.1
    exact (P.lower hu.gate hu.edge).not_ge
      (hm y (mem_filter.mpr ⟨P.node hu.gate,hc.next hu⟩))
  choose τ hτ h using hh
  exact ⟨⟨τ,hτ,fun i => (h i).1,fun i => (h i).2⟩⟩

end QGCT.Gap.PairTests.Isolation
