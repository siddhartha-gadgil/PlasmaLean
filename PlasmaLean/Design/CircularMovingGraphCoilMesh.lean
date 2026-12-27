/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module


public import PlasmaLean.Design.CircularMovingGraphGasMesh
public import PlasmaLean.Design.CircularMovingGraphCoilSmooth

/-! # Self-consistent meshes on the two corrected coil domains -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist

open Set MeasureTheory Fields Filter Topology Bath
open PlasmaLean.Circular.Construction.Flow
open Harmonic Axis Control Forms Contract CircleEquation
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open PhaseData CoilControl CoilControl.SmoothBoundary
open scoped ContDiff

/-- A single oriented torus supplies the boundary integrals for every mesh
size, potential basis and admissible velocity update. -/
def MeshDomain (B : Space → Space) (U : Set Space) (K : ℝ × ℝ → Space) : Prop :=
  ∃ (w : ExitChart U K wallCell) (N : ℝ × ℝ → Space) (J : ℝ × ℝ → ℝ), w.Outward N J ∧
  ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ψ : Space → V}, ContDiff ℝ 2 ψ → HasCompactSupport ψ → (∀ y ∈ frontier U, ψ y = 0) →
  ∀ {ι : Type} [Fintype ι] {h T : ℝ} {b₀ M Q : ι → ℝ}, 0 ≤ h → 0 < T → (∀ i, 0 < M i) →
  ∀ (k : ℕ → VelocityUpdate ψ U T b₀ M Q) (f : GasState U T b₀ M),
    ∃ (x : ℕ → GasState U T b₀ M) (u : ∀ n, GasFlight B ψ U K wallCell N J h T b₀ M Q (x n)),
      x 0 = f ∧ (∀ n, x (n+1) = (k n).apply (u n).gas) ∧
      (∀ n i, 0 ≤ (u n).loss i) ∧
      (∀ n i, gasMass U ((x n).val i) + ∑ j ∈ Finset.range n, (u j).loss i = gasMass U (f.val i)) ∧
      ∀ n, totalFree ψ U T b₀ M Q (x n).val +
        (∑ j ∈ Finset.range n, ((k j).drop (u j).gas + (u j).output)) ≤
          totalFree ψ U T b₀ M Q f.val

namespace GraphMetric

theorem AbsorbingSurface.mesh {R z : ℝ → ℝ → ℝ} (a : AbsorbingSurface R z)
    {B : Space → Space} (c : ContDiff ℝ 1 B) (k : HasCompactSupport B) :
    MeshDomain B (core R z) (torusMap R z) := by
  obtain ⟨⟨g⟩,w,N,J,b⟩ := a
  refine ⟨w,N,J,b,?_⟩
  intro V _ _ _ ψ s cp van ι _ h T b₀ M Q ph pt pm u f
  exact gas_mesh b g c k s cp van ph pt pm u f

/-- For the inner domain the field is exact up to exit. For the outer domain
the approximations have a common magnetic bound and converge in L¹. -/
theorem coil_equilibrium_mesh (μ p q τ : ℝ) (hp : 0 < μ) (pq : q < p)
    (qh : 0 < q) (pt : 0 < τ) :
    ∃ (l : ℝ) (K : Set Space), 0 < l ∧ IsCompact K ∧
      ∃ (N : ℕ) (m : Fin N → Mount), (∀ i, LoopOK K (m i).line) ∧
        ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∃ amps : Fin N → ℝ,
          let J := totalCurrent m ρ amps
          let C := ⋃ i, (m i).tube ρ
          0 < N ∧ 0 < volume (Function.support J) ∧
          ∃ (j : Jet K 0) (A B D F : AnglePoint → Space) (v : TraceVacuum l j A B D F),
            j = jet K 0 (volumeField μ J) ∧
            Stress.Equilibrium Cᶜ μ (v.pressure p q) (v.field (volumeField μ J)) ∧
            VacuumField (core v.R v.z) (v.field (volumeField μ J)) ∧
            (∃ G, EqOn G (v.field (volumeField μ J)) (core v.R v.z) ∧
              MeshDomain G (core v.R v.z) (torusMap v.R v.z)) ∧
            ∃ (M : ℝ) (Y : ℕ → Space → Space), 0 < M ∧
              (∀ k, MeshDomain (Y k) (core v.S v.w) (torusMap v.S v.w)) ∧
              (∀ k x, ‖Y k x‖ ≤ M) ∧
              Tendsto (fun k => ∫ x in core v.S v.w,
                ‖Y k x - v.field (volumeField μ J) x‖) atTop (𝓝 0) := by
  obtain ⟨l,K,pl,cp,N,m,ok,go⟩ := coil_equilibrium_wall μ p q τ hp pq qh pt
  refine ⟨l,K,pl,cp,N,m,ok,?_⟩
  filter_upwards [go] with ρ h
  obtain ⟨amps,nz,pv,j,A,B,D,F,v,e,bal,vac,inner,outer⟩ := h
  let H := volumeField μ (totalCurrent m ρ amps)
  obtain ⟨G,c,k,_,eq⟩ := v.inner_extension H
  obtain ⟨M,Y,pm,b,_,_,lim⟩ := v.field_smooth_prescription H
  exact ⟨amps,nz,pv,j,A,B,D,F,v,e,bal,vac,⟨G,eq,inner.mesh c k⟩,M,Y,pm,
    fun n => outer.mesh ((b n).1.of_le (by simp)) (b n).2.1,fun n => (b n).2.2,lim⟩

end GraphMetric
end PlasmaLean.Circular.Construction.Flow.Persist
