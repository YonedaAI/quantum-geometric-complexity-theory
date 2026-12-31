module

public import QGCT.Gap.IsolationCross

/-!
# Tracing deletable binary gates in the actual program

The normalized semantic graph remembers which gates
have to disappear under restriction. Different such
vertices require different normalized outputs among
the original deleted binary gates.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {ρ : BitString r → BitString n} {S T : Pool n} {Z : Finset (Wire n)}
  {f x y z : Wire n} {p : Program signature n k}

def Flat (ρ : BitString r → BitString n) (x : Wire n) :=
  ∀ s, x (ρ s) = x (ρ (ground r))

@[simp] theorem flat_normalize : Flat ρ (normalize x) ↔ Flat ρ x := by
  simp [Flat,normalize]

def Gone (ρ : BitString r → BitString n) (o : Op) (v : Fin (signature.Arity o) → Wire n) :=
  Cslib.Circuits.Boolean.binaryCost o = 1 ∧
    (Flat ρ (applyGate o v) ∨ ∃ i, Flat ρ (v i))

def drops (ρ : BitString r → BitString n) : {k : ℕ} → Program signature n k → Finset (Wire n)
  | _, .empty => ∅
  | _, .gate p l =>
    let v := fun i => p.wireFunction interpretation (l.wires i)
    if Gone ρ l.op v then insert (normalize (applyGate l.op v)) (drops ρ p) else drops ρ p

def Trace (ρ : BitString r → BitString n) (Z : Finset (Wire n)) (z x y : Wire n) :=
  Step (fun _ => False) z x y ∧ z ≠ (fun _ => false) ∧ (Flat ρ z ∨ Flat ρ x ∨ Flat ρ y → z ∈ Z)

abbrev Graph (ρ : BitString r → BitString n) (Z : Finset (Wire n)) :=
  Net (base n) (Trace ρ Z)

def Traced (ρ : BitString r → BitString n) (Z : Finset (Wire n)) (S : Pool n) :=
  ∃ P : Graph ρ Z, ∀ x ∈ S, normalize x = (fun _ => false) ∨ normalize x ∈ P.all

theorem Traced.shrink (h : Traced ρ Z S) (hs : T ⊆ S) : Traced ρ Z T := by
  obtain ⟨P,hp⟩ := h
  exact ⟨P,fun _ ht => hp _ (hs ht)⟩

theorem Traced.binary (h : Traced ρ Z S) (hx : x ∈ S) (hy : y ∈ S)
    (hd : Depends z x y) (hl : Stops z x) (hr : Stops z y)
    (hf : Flat ρ z ∨ Flat ρ x ∨ Flat ρ y → normalize z ∈ Z) :
    Traced ρ Z (insert z S) := by
  obtain ⟨P,hp⟩ := h
  by_cases he : normalize z = (fun _ => false) ∨ normalize z ∈ P.all
  · exact ⟨P,fun _ hu => (Set.mem_insert_iff.mp hu).elim (fun h => h.symm ▸ he) (hp _)⟩
  have hn : normalize z ∉ P.all := fun hm => he (Or.inr hm)
  have hz : normalize z ≠ fun _ => false := fun h => he (Or.inl h)
  have hu (v) (hv : v ∈ S) : ¬ ∀ a b, normalize z a ≠ normalize z b → normalize v a ≠ normalize v b := by
    intro hf
    apply he
    rw [unary hf hz]
    exact hp _ hv
  have hd := depends_normalize hd
  have hv : normalize x ∈ P.all := (hp x hx).resolve_left fun h =>
    hu y hy (fun a b he => (hd a b he).resolve_left (by rw [h]; simp))
  have hw : normalize y ∈ P.all := (hp y hy).resolve_left fun h =>
    hu x hx (fun a b he => (hd a b he).resolve_right (by rw [h]; simp))
  have hne : normalize x ≠ normalize y := fun h => hu y hy (fun a b he => by
    have := hd a b he
    rw [h] at this
    exact or_self_iff.mp this)
  have hh : Trace ρ Z (normalize z) (normalize x) (normalize y) :=
    ⟨⟨fun _ => normalized z,hd,fun _ _ h => h.elim,hl.normalize,hr.normalize⟩,hz,by simpa using hf⟩
  obtain ⟨Q,hq,_⟩ := P.add_node hv hw hne hn hh
  refine ⟨Q,fun f hf => ?_⟩
  rw [hq]
  rcases Set.mem_insert_iff.mp hf with rfl|hf
  · exact Or.inr (mem_insert_self _ _)
  exact (hp _ hf).imp_right mem_insert_of_mem

theorem Traced.gate (h : Traced ρ Z S) (o : Op) (v : Fin (signature.Arity o) → Wire n)
    (hv : ∀ i, v i ∈ S) (ho : Gone ρ o v → normalize (applyGate o v) ∈ Z) :
    Traced ρ Z (insert (applyGate o v) S) := by
  cases o with
  | and =>
    refine h.binary (hv 0) (hv 1) ?_ ⟨false,?_⟩ ⟨false,?_⟩ ?_
    · intro a b he
      by_contra! hn
      exact he (congrArg₂ Bool.and hn.1 hn.2)
    · intro a b ha hb
      change (v 0 a && v 1 a) = (v 0 b && v 1 b)
      simp [ha,hb]
    · intro a b ha hb
      change (v 0 a && v 1 a) = (v 0 b && v 1 b)
      simp [ha,hb]
    rintro (hz|hx|hy)
    · exact ho ⟨rfl,Or.inl hz⟩
    · exact ho ⟨rfl,Or.inr ⟨0,hx⟩⟩
    exact ho ⟨rfl,Or.inr ⟨1,hy⟩⟩
  | or =>
    refine h.binary (hv 0) (hv 1) ?_ ⟨true,?_⟩ ⟨true,?_⟩ ?_
    · intro a b he
      by_contra! hn
      exact he (congrArg₂ Bool.or hn.1 hn.2)
    · intro a b ha hb
      change (v 0 a || v 1 a) = (v 0 b || v 1 b)
      simp [ha,hb]
    · intro a b ha hb
      change (v 0 a || v 1 a) = (v 0 b || v 1 b)
      simp [ha,hb]
    rintro (hz|hx|hy)
    · exact ho ⟨rfl,Or.inl hz⟩
    · exact ho ⟨rfl,Or.inr ⟨0,hx⟩⟩
    exact ho ⟨rfl,Or.inr ⟨1,hy⟩⟩
  | const b =>
    obtain ⟨P,hp⟩ := h
    refine ⟨P,fun f hf => ?_⟩
    rcases Set.mem_insert_iff.mp hf with rfl|hf
    · exact Or.inl (by funext a; change (b ^^ b) = false; simp)
    exact hp _ hf
  | not =>
    obtain ⟨P,hp⟩ := h
    refine ⟨P,fun f hf => ?_⟩
    rcases Set.mem_insert_iff.mp hf with rfl|hf
    · have he : normalize (applyGate Op.not v) = normalize (v 0) := by
        funext a
        change ((!v 0 a) ^^ (!v 0 (ground n))) = (v 0 a ^^ v 0 (ground n))
        simp
      rw [he]
      exact hp _ (hv 0)
    exact hp _ hf

theorem traced (p : Program signature n k) (h : drops ρ p ⊆ Z) :
    Traced ρ Z (available interpretation p) := by
  induction p with
  | empty =>
    refine ⟨Net.empty _ _,?_⟩
    rintro _ ⟨w,rfl⟩
    cases w with
    | input i =>
      right
      change normalize (source i) ∈ _
      rw [normalized_input]
      exact Net.inp _ (mem_base.mpr ⟨i,rfl⟩)
    | gate i => exact Fin.elim0 i
  | gate p l ih =>
    let v := fun i => p.wireFunction interpretation (l.wires i)
    change (if Gone ρ l.op v then insert (normalize (applyGate l.op v)) (drops ρ p)
      else drops ρ p) ⊆ Z at h
    have hp : drops ρ p ⊆ Z := by
      split at h
      · exact (subset_insert _ _).trans h
      exact h
    have hz (hg : Gone ρ l.op v) : normalize (applyGate l.op v) ∈ Z := by
      rw [ite_eq_left hg] at h
      exact h (mem_insert_self _ _)
    exact ((ih hp).gate l.op v (fun i => ⟨l.wires i,rfl⟩) hz).shrink (available_step p l)


def Graph.forget (P : Graph ρ Z) : Scheme (n:=n) (fun _ => False) where
  gates := P.gates
  args := P.args
  rank := P.rank
  fresh := P.fresh
  earlier := P.earlier
  valid := by
    intro z hz
    obtain ⟨x,y,hx,hy,h⟩ := P.valid _ hz
    exact ⟨x,y,hx,hy,h.1⟩

variable {e : Vertex ⊕ Fin r ≃ Fin n}

theorem Graph.deleted (P : Graph (install e (ground 7)) Z) :
    Isolation.deleted (outsideSlice e) P.forget ⊆ Z.erase (fun _ => false) := by
  intro z hz
  obtain ⟨hg,hz⟩ := mem_filter.mp hz
  obtain ⟨x,y,_,h,_,hn,hh⟩ := P.valid _ hg
  refine mem_erase.mpr ⟨hn,hh ?_⟩
  rcases hz with hz|⟨w,hw,hf⟩
  · exact Or.inl (fun a => hz a trivial)
  change w ∈ P.args z at hw
  rw [h,mem_insert,mem_singleton] at hw
  rcases hw with rfl|rfl
  · exact Or.inr (Or.inl (fun a => hf a trivial))
  exact Or.inr (Or.inr (fun a => hf a trivial))

/-- Ten different normalized binary outputs disappear after
setting the designated seven inputs to zero. -/
theorem ten_drops (hf : Independent e f) (hp : f ∈ available interpretation p) :
    10 ≤ ((drops (install e (ground 7)) p).erase (fun _ => false)).card := by
  obtain ⟨P,hP⟩ := traced (ρ:=install e (ground 7)) p Finset.Subset.rfl
  have hh := hP _ hp
  rw [normalized_eq hf.zero] at hh
  have hn : f ≠ (fun _ => false) := by
    intro h
    have hg := hf.eq (ground r) hf.starting (pair 6 3)
    rw [h] at hg
    exact (by decide : false ≠ seven (pair 6 3)) hg
  obtain ⟨Q,hQ,_⟩ := P.trim (hh.resolve_left hn)
  have ht : (Graph.forget Q).Trimmed f := ⟨hQ.output,hQ.used⟩
  exact (eliminate ht hf).trans (card_le_card (Graph.deleted Q))

end QGCT.Gap.PairTests.Isolation
