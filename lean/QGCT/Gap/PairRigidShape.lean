module

public import QGCT.Gap.PairRigidPort

/-!
# A finite obstruction at a repeated robust input

Two immediate users yield four cross-pair masks and
a mask on each of the two private inputs. This describes
properties of the output alone.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n m k : ℕ} {V : Type}

variable {D : BitString n → Prop} {P : Scheme D} {H : Finset (Wire n)}
  {f d e : Wire n} {i j u a b v : Fin n} {α β γ δ : Bool}

structure Masks (f : Wire n) (i a u b v : Fin n) (α β γ δ : Bool) : Prop where
  ia : i ≠ a
  ib : i ≠ b
  iu : i ≠ u
  iv : i ≠ v
  au : a ≠ u
  av : a ≠ v
  bu : b ≠ u
  bv : b ≠ v
  uv : u ≠ v
  ab_mask : Mute f i a α b γ
  av_mask : Mute f i a α v δ
  ub_mask : Mute f i u β b γ
  uv_mask : Mute f i u β v δ
  left : ∃ η, Mute f u i η a (!α)
  right : ∃ η, Mute f v i η b (!γ)

theorem Port.shapes (A : Port P H i a u d α β) (B : Port P H i b v e γ δ)
    (h : P.Saturated H f) (hf : ∀ j, source j ∈ H → Stable f j)
    (he : d ≠ e) (hu : P.users (source i) = {d,e}) (hi : source i ∈ P.forks) :
    Masks f i a u b v α β γ δ := by
  have ha : source a ∈ P.forks := A.peer ▸ A.arm.repeated
  have hb : source b ∈ P.forks := B.peer ▸ B.arm.repeated
  have hn : source u ∉ P.forks := A.input ▸ A.arm.ordinary
  have hv : source v ∉ P.forks := B.input ▸ B.arm.ordinary
  have neq {j k : Fin n} (h : source j ∈ P.forks) (h' : source k ∉ P.forks) : j ≠ k :=
    fun he => h' (he ▸ h)
  have h₁ := h.used.toTrimmed
  have h₂ := h.fresh
  refine ⟨fun h => A.arm.different (A.peer.trans (congrArg source h.symm)),
    fun h => B.arm.different (B.peer.trans (congrArg source h.symm)),
    neq hi hn,neq hi hv,neq ha hn,neq ha hv,neq hb hn,neq hb hv,
    fun hm => A.arm.port_other h.guarded.subset B.arm he
      (A.input.trans ((congrArg source hm).trans B.input.symm)),?_,?_,?_,?_,
    A.masked_input B h₁ h₂ hu hi (hf v B.input_mem),
    B.masked_input A h₁ h₂ (hu.trans (by ext; simp [or_comm])) hi (hf u A.input_mem)⟩
  · exact fun s t h a b c d =>
      A.blocked B h₁ h₂ hu h (Or.inl (A.first s t a b)) (Or.inl (B.first s t c d))
  · exact fun s t h a b c d =>
      A.blocked B h₁ h₂ hu h (Or.inl (A.first s t a b)) (Or.inr (B.second s t c d))
  · exact fun s t h a b c d =>
      A.blocked B h₁ h₂ hu h (Or.inr (A.second s t a b)) (Or.inl (B.first s t c d))
  exact fun s t h a b c d =>
    A.blocked B h₁ h₂ hu h (Or.inr (A.second s t a b)) (Or.inr (B.second s t c d))

theorem port (h : P.Saturated H f) (A : P.Arm H (source i) d) :
    ∃ a u α β, Nonempty (Port P H i a u d α β) := by
  obtain ⟨a,ha⟩ := mem_base.mp (h.guarded.subset A.peer_mem)
  obtain ⟨u,hu⟩ := mem_base.mp (h.guarded.subset A.primary)
  exact ⟨a,u,port_exists A ha.symm hu.symm⟩

theorem masks_of_fork (h : P.Saturated H f) (hf : ∀ j, source j ∈ H → Stable f j)
    (hi : source i ∈ H) (he : source i ∈ P.forks) :
    ∃ a u b v, source a ∈ H ∧ source u ∈ H ∧ source b ∈ H ∧ source v ∈ H ∧
      ∃ α β γ δ, Masks f i a u b v α β γ δ := by
  obtain ⟨d,e,hne,hu,⟨A⟩,⟨B⟩⟩ := h.arms hi he
  obtain ⟨a,u,α,β,⟨C⟩⟩ := port h A
  obtain ⟨b,v,γ,δ,⟨D⟩⟩ := port h B
  exact ⟨a,u,b,v,C.peer_mem,C.input_mem,D.peer_mem,D.input_mem,
    _,_,_,_,C.shapes D h hf hne hu he⟩

theorem exterior_flexible (h : P.Saturated H f) (hf : ∀ j, source j ∈ H → Stable f j)
    (hd : d ∈ P.exterior) (ξ : Bool) : ∃ s, d s = ξ := by
  obtain ⟨hg,_⟩ := Net.mem_exterior.mp hd
  obtain ⟨x,y,_,ha,_⟩ := P.valid _ hg
  obtain ⟨hx,hr⟩ := h.exterior_input hd (show x ∈ P.args d by simp [ha])
  obtain ⟨i,rfl⟩ := mem_base.mp (h.guarded.subset hx)
  have hu : d ∈ P.users (source i) := Net.mem_users.mpr ⟨hg,by simp [ha]⟩
  obtain ⟨A⟩ := h.fork_arm hx hr hu
  obtain ⟨e,he,hen⟩ := exists_mem_ne (s:=P.users (source i))
    (by change 1 < P.degree _; rw [h.fork_degree hr]; decide) d
  obtain ⟨B⟩ := h.fork_arm hx hr he
  have hd : P.users (source i) = {d,e} := by
    symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,hu,he]
    rw [card_pair hen.symm]
    exact (h.fork_degree hr).le
  obtain ⟨a,u,α,β,⟨C⟩⟩ := port h A
  obtain ⟨b,v,γ,δ,⟨D⟩⟩ := port h B
  obtain ⟨s,t,hn,_⟩ := C.struck D h.used.toTrimmed h.fresh hd hr (hf _ D.input_mem)
  have hv : d s = ξ ∨ d t = ξ := by revert hn; cases d s <;> cases d t <;> cases ξ <;> simp
  exact hv.elim (fun he => ⟨_,he⟩) (fun he => ⟨_,he⟩)

end QGCT.Gap.PairTests
