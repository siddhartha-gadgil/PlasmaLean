/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module


public import PlasmaLean.Design.CircularMovingGraphCoilMesh
public import PlasmaLean.Design.CircularMovingGraphGasAngularUpdate

/-! # Exact mass and free-energy accounting with angular scattering on the coil domains -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set MeasureTheory Fields Bath

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {B : Space → Space} {ψ : Space → V} {T h : ℝ}
  {K : ℝ × ℝ → Space} {U : Set Space}
  {ι : Type} [Fintype ι] {M Q b₀ : ι → ℝ}

/-- For the angular update the prefix inequality is an equality with an
explicit nonnegative term in addition to the signed wall contribution. -/
theorem MeshDomain.pitch (a : MeshDomain B U K) (op : IsOpen U)
    (s : ContDiff ℝ 2 ψ) (cp : HasCompactSupport ψ)
    (van : ∀ y ∈ frontier U, ψ y = 0)
    (ph : 0 ≤ h) (pt : 0 < T) (pm : ∀ i, 0 < M i) (Q : ι → ℝ)
    (ν : ι → ℝ → ℝ) (c : ∀ i, Measurable (ν i)) (f : GasState U T b₀ M) :
    let θ := fun i r => angularStep (ν i r) h
    ∃ (w : ExitChart U K wallCell) (N : ℝ × ℝ → Space) (J : ℝ × ℝ → ℝ),
      w.Outward N J ∧ ∃ (x : ℕ → GasState U T b₀ M)
        (u : ∀ n, GasFlight B ψ U K wallCell N J h T b₀ M Q (x n)),
        x 0 = f ∧
        (∀ n i, (x (n+1)).val i = angularGas (θ i) ((u n).gas.val i)) ∧
        (∀ n i, 0 ≤ (u n).loss i) ∧
        (∀ n i, 0 ≤ angularLoss (θ i) U T ((u n).gas.val i)) ∧
        (∀ n i, gasMass U ((x n).val i) + ∑ j ∈ Finset.range n, (u j).loss i =
          gasMass U (f.val i)) ∧
        ∀ n, totalFree ψ U T b₀ M Q (x n).val +
          (∑ j ∈ Finset.range n, ((∑ i, angularLoss (θ i) U T ((u j).gas.val i)) +
            (u j).output)) = totalFree ψ U T b₀ M Q f.val := by
  intro θ
  have hm (i : ι) : Measurable (θ i) := by unfold θ angularStep; fun_prop
  obtain ⟨R,bd⟩ := cp.exists_bound_of_continuous s.continuous
  let k := pitchUpdate op s.continuous (fun y _ => bd y) pt b₀ M Q ν c h
  obtain ⟨w,N,J,b,go⟩ := a
  obtain ⟨x,u,z,nx,p,num,_⟩ := go s cp van ph pt pm (fun _ => k) f
  refine ⟨w,N,J,b,x,u,z,fun n i => ?_,p,fun n i =>
    angularLoss_nonneg pt ((u n).gas.property i) _,num,?_⟩
  · rw [nx]; rfl
  intro n
  induction n with
  | zero => simp [z]
  | succ n ih =>
    rw [nx,Finset.sum_range_succ]
    have energy : totalFree ψ U T b₀ M Q (u n).gas.val + (u n).output =
        totalFree ψ U T b₀ M Q (x n).val := (u n).balance
    have drop : totalFree ψ U T b₀ M Q (k.apply (u n).gas).val +
        (∑ i, angularLoss (θ i) U T ((u n).gas.val i)) =
        totalFree ψ U T b₀ M Q (u n).gas.val :=
      angularState_free op hm s.continuous (fun y _ => bd y) (u n).gas
    linarith only [ih,energy,drop]

end PlasmaLean.Circular.Construction.Flow.Persist
