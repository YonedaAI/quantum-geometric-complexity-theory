module

public import QGCT.Gap.DirectLoss
public import QGCT.Gap.DirectFavored

/-!
# Pinning a whole block

A rejected setting of one block leaves the same readout
on the remaining blocks. Cold vertices of the resulting
slice are precisely the wires fixed over all rejected
settings of the outside blocks.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n m k : ℕ} {V : Type}

variable {D : BitString n → Prop} {P : Scheme D} {x y z f : Wire n} {i j : Fin n}
  {s t a b : BitString n}

variable {r : ℕ} {e : Fin (m+1) × Vertex ≃ Fin n} {d : Fin m × Vertex ≃ Fin r}
  {u : Fin (m+1)} {p : Row}

def put (e : Fin (m+1) × Vertex ≃ Fin n) (d : Fin m × Vertex ≃ Fin r)
    (u : Fin (m+1)) (p : Row) (s : BitString r) : BitString n := fun i =>
  Fin.insertNth (α:=fun _ => Row) u p (fun j v => s (d (j,v))) (e.symm i).1 (e.symm i).2

@[simp] theorem put_here (e : Fin (m+1) × Vertex ≃ Fin n) (d : Fin m × Vertex ≃ Fin r)
    (u : Fin (m+1)) (p : Row) (s : BitString r) (v : Vertex) :
    put e d u p s (e (u,v)) = p v := by simp [put]

@[simp] theorem put_there (e : Fin (m+1) × Vertex ≃ Fin n) (d : Fin m × Vertex ≃ Fin r)
    (u : Fin (m+1)) (p : Row) (s : BitString r) (j : Fin m) (v : Vertex) :
    put e d u p s (e (u.succAbove j,v)) = s (d (j,v)) := by simp [put]

def outside (e : Fin (m+1) × Vertex ≃ Fin n) (d : Fin m × Vertex ≃ Fin r)
    (u : Fin (m+1)) (s : BitString n) : BitString r :=
  fun i => s (e (u.succAbove (d.symm i).1,(d.symm i).2))

@[simp] theorem put_outside (e : Fin (m+1) × Vertex ≃ Fin n) (d : Fin m × Vertex ≃ Fin r)
    (u : Fin (m+1)) (p : Row) (s : BitString n) :
    put e d u p (outside e d u s) = paint e u p s := by
  funext i
  obtain ⟨⟨j,v⟩,rfl⟩ := e.surjective i
  rcases Fin.eq_self_or_eq_succAbove u j with rfl|⟨j,rfl⟩
  · simp
  simp [outside,Fin.succAbove_ne]

@[simp] theorem outside_put (e : Fin (m+1) × Vertex ≃ Fin n) (d : Fin m × Vertex ≃ Fin r)
    (u : Fin (m+1)) (p : Row) (s : BitString r) :
    outside e d u (put e d u p s) = s := by
  funext i
  obtain ⟨⟨j,v⟩,rfl⟩ := d.surjective i
  simp [outside]

@[simp] theorem put_ground (e : Fin (m+1) × Vertex ≃ Fin n) (d : Fin m × Vertex ≃ Fin r)
    (u : Fin (m+1)) (p : Row) :
    put e d u p (ground r) = paint e u p (ground n) :=
  put_outside e d u p (ground n)

@[simp] theorem paint_put (e : Fin (m+1) × Vertex ≃ Fin n) (d : Fin m × Vertex ≃ Fin r)
    (u : Fin (m+1)) (p : Row) (s : BitString r) :
    paint e u p (put e d u p s) = put e d u p s := by
  rw [← put_outside e d,outside_put]

theorem outside_dark (d : Fin m × Vertex ≃ Fin r) (u : Fin (m+1))
    (hs : readout e s = false) : readout d (outside e d u s) = false := by
  rw [readout,combined,decide_eq_false_iff_not] at hs ⊢
  rintro ⟨j,hj⟩
  exact hs ⟨u.succAbove j,by simpa [outside] using hj⟩

theorem read_put (e : Fin (m+1) × Vertex ≃ Fin n) (d : Fin m × Vertex ≃ Fin r)
    (u : Fin (m+1)) (hp : seven p = false) (s : BitString r) :
    readout e (put e d u p s) = readout d s := by
  apply Bool.eq_iff_iff.mpr
  simp only [readout,combined,decide_eq_true_eq,Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨j,hj⟩
    rcases Fin.eq_self_or_eq_succAbove u j with rfl|⟨j,rfl⟩
    · simp [hp] at hj
    exact ⟨j,by simpa using hj⟩
  rintro ⟨j,hj⟩
  exact ⟨u.succAbove j,by simpa using hj⟩

def pin (e : Fin (m+1) × Vertex ≃ Fin n) (d : Fin m × Vertex ≃ Fin r)
    (u : Fin (m+1)) (p : Row) : Slice n r where
  map := put e d u p
  dark s := readout d s = false
  zero := zero_read d
  free i := e (u.succAbove (d.symm i).1,(d.symm i).2)
  inputs := by
    intro i
    obtain ⟨⟨j,v⟩,rfl⟩ := e.surjective i
    rcases Fin.eq_self_or_eq_succAbove u j with rfl|⟨j,rfl⟩
    · exact Or.inl ⟨p v,fun s => by simp⟩
    exact Or.inr ⟨d (j,v),by simp,fun s => by simp⟩

theorem cold_pin (d : Fin m × Vertex ≃ Fin r) (hp : seven p = false) :
    (pin e d u p).Cold x ↔ Fixed e u p x := by
  change (∀ s, readout d s = false → x (put e d u p s) = x (put e d u p (ground r))) ↔ _
  constructor
  · intro h a ha
    simpa using h _ (outside_dark d u ha)
  intro h s hs
  have hh := h (put e d u p s) (by rw [read_put _ _ _ hp,hs])
  simpa using hh

theorem pinned (d : Fin m × Vertex ≃ Fin r) [Nonempty (Fin m)]
    (ht : P.Used (readout e)) (u : Fin (m+1)) (hp : seven p = false) :
    ∃ Q : Scheme (n:=r) (fun _ => False), Q.Used (readout d) ∧
      Q.gates.card + n + (∑ x ∈ coldSet (pin e d u p) P, P.excess x) +
        losses (pin e d u p) P ≤ r + P.gates.card := by
  have hr := combined_reads d.toEmbedding
  have ha : ∃ s, readout d s = true := by
    obtain ⟨s,hs⟩ := Function.ne_iff.mp hr.nonzero
    exact ⟨s,Bool.eq_true_of_not_eq_false hs⟩
  have hh : readout e ∘ (pin e d u p).map = readout d := funext (read_put _ _ _ hp)
  have hd (s) (hs : (pin e d u p).dark s) : readout e ((pin e d u p).map s) = false :=
    (congrFun hh s).trans hs
  obtain ⟨g,hg,Q,hQ,_,hb⟩ := compression (pin e d u p) ht hd
    (by obtain ⟨s,hs⟩ := ha; exact ⟨s,(congrFun hh s).trans hs⟩)
  rw [hh] at hg
  have he := Fits.exact (u:=readout d) hg
  subst g
  exact ⟨Q,used hQ (hr.all d.surjective) (hr.nonbase d.surjective),hb⟩

end QGCT.Gap.PairTests
