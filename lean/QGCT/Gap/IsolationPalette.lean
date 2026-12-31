module

public import QGCT.Gap.IsolationChain

/-!
# Recording available polarities of a Boolean circuit

Each normalized vertex is charged for precisely the
raw polarities chosen to represent it. The palette
also allows designated output merges whose operands
are constant on a common rejected set.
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

def palette (a : BitString n) : {k : ℕ} → Program signature n k → Finset (Wire n)
  | _, .empty => univ.image (fun i => source i ∘ shift a)
  | _, .gate p l =>
    let v := fun i => p.wireFunction interpretation (l.wires i) ∘ shift a
    insert (applyGate l.op v) (palette a p)

theorem card_palette (a : BitString n) (p : Program signature n k) :
    (palette a p).card ≤ n + k := by
  induction p with
  | empty => simpa [palette] using (card_image_le (s:=univ) (f:=fun i => source i ∘ shift a))
  | gate p l ih =>
    rw [palette,Nat.add_succ]
    exact (card_insert_le _ _).trans (Nat.succ_le_succ ih)

theorem in_palette (a : BitString n) (hx : x ∈ available interpretation p) :
    x ∘ shift a ∈ palette a p := by
  induction p with
  | empty =>
    obtain ⟨w,rfl⟩ := hx
    cases w with
    | input i => exact mem_image_of_mem _ (mem_univ i)
    | gate i => exact Fin.elim0 i
  | gate p l ih =>
    rcases Set.mem_insert_iff.mp (available_step p l hx) with rfl|hx
    · exact mem_insert_self _ _
    exact mem_insert_of_mem (ih hx)

theorem primary (p : Program signature n k) (a : BitString n) (i) :
    source i ∘ shift a ∈ palette a p := in_palette _ ⟨.input i,rfl⟩

def entry (F : Bool → Bool → Bool) (x y : Wire n) : Wire n := fun s => F (x s) (y s)

def Physical (A : Finset (Wire n)) (z x y : Wire n) :=
  ∃ F, (F = Bool.and ∨ F = Bool.or) ∧
    ∃ u ∈ A, ∃ v ∈ A, normalize u = x ∧ normalize v = y ∧
      entry F u v ∈ A ∧ normalize (entry F u v) = z

def Dark (D : BitString n → Prop) (x : Wire n) := ∀ s, D s → x s = false

def Annot (D : BitString n → Prop) (A : Finset (Wire n)) (z x y : Wire n) :=
  Physical A z x y ∨ (z ∈ A ∧ Dark D x ∧ Dark D y)

def Label (D : BitString n → Prop) (A : Finset (Wire n)) (z x y : Wire n) :=
  Step (fun _ => False) z x y ∧ z (ground n) = false ∧ Annot D A z x y

abbrev Diagram (D : BitString n → Prop) (A : Finset (Wire n)) := Net (base n) (Label D A)

def Encoded (D : BitString n → Prop) (A : Finset (Wire n)) (S : Pool n) :=
  ∃ T : Diagram D A, ∀ x ∈ S, normalize x = (fun _ => false) ∨ normalize x ∈ T.all

variable {S T : Pool n}

theorem Encoded.shrink (h : Encoded D A S) (hs : T ⊆ S) : Encoded D A T := by
  obtain ⟨P,hp⟩ := h
  exact ⟨P,fun _ ht => hp _ (hs ht)⟩

theorem Encoded.binary (h : Encoded D A S) (hx : x ∈ S) (hy : y ∈ S)
    (hd : Depends z x y) (hl : Stops z x) (hr : Stops z y)
    (hf : Annot D A (normalize z) (normalize x) (normalize y)) :
    Encoded D A (insert z S) := by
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
  have hh : Label D A (normalize z) (normalize x) (normalize y) :=
    ⟨⟨fun _ => normalized z,hd,fun _ _ h => h.elim,hl.normalize,hr.normalize⟩,normalized z,hf⟩
  obtain ⟨Q,hq,_⟩ := P.add_node hv hw hne hn hh
  refine ⟨Q,fun f hf => ?_⟩
  rw [hq]
  rcases Set.mem_insert_iff.mp hf with rfl|hf
  · exact Or.inr (mem_insert_self _ _)
  exact (hp _ hf).imp_right mem_insert_of_mem

theorem Encoded.gate (h : Encoded D A S) (o : Op) (v : Fin (signature.Arity o) → Wire n)
    (hv : ∀ i, v i ∈ S) (ha : ∀ i, v i ∈ A)
    (ho : applyGate o v ∈ A) :
    Encoded D A (insert (applyGate o v) S) := by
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
    exact Or.inl ⟨Bool.and,Or.inl rfl,v 0,ha 0,v 1,ha 1,rfl,rfl,ho,rfl⟩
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
    exact Or.inl ⟨Bool.or,Or.inr rfl,v 0,ha 0,v 1,ha 1,rfl,rfl,ho,rfl⟩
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


@[simp] theorem source_shift (a : BitString n) (i : Fin n) :
    normalize (source i ∘ shift a) = source i := by
  funext t
  simp [normalize,shift,source,ground]

theorem encoded (D : BitString n → Prop) (h : palette a p ⊆ A) :
    Encoded D A ↑(palette a p) := by
  induction p with
  | empty =>
    refine ⟨Net.empty _ _,?_⟩
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    right
    rw [source_shift]
    exact Net.inp _ (mem_base.mpr ⟨i,rfl⟩)
  | gate p l ih =>
    let v := fun i => p.wireFunction interpretation (l.wires i) ∘ shift a
    change insert (applyGate l.op v) (palette a p) ⊆ A at h
    have hs : palette a p ⊆ A := (subset_insert _ _).trans h
    have hv (i) : v i ∈ palette a p := in_palette _ ⟨l.wires i,rfl⟩
    rw [palette,coe_insert]
    exact (ih hs).gate l.op v hv (fun i => hs (hv i)) (h (mem_insert_self _ _))

def Diagram.scheme (T : Diagram D A) : Scheme (n:=n) (fun _ => False) where
  gates := T.gates
  args := T.args
  rank := T.rank
  fresh := T.fresh
  earlier := T.earlier
  valid := by
    intro z hz
    obtain ⟨x,y,hx,hy,h⟩ := T.valid _ hz
    exact ⟨x,y,hx,hy,h.1⟩

end QGCT.Gap.PairTests.Isolation.Certificate
