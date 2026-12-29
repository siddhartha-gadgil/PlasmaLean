/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleComparisonMeasuredPlan

/-! # A ten-second comparison without a field tuning or positive-scattering requirement -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Evolution

open Material WallVacuum
namespace Scale
namespace Comparison

open Bath.Burn Bath.Burn.Rel Rel.Mild
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Flight Flight.Species
open Pulse Cuts PhaseData
open Spatial Stress MeteredRun
open scoped NNReal

variable {τ b c perm ξ η k L T Λ t : ℝ} {w : Device τ b} {D : Set Space}
    {P : ℝ → Space ≃ₜ Space} {C δ ρ σ ε : ℝ}

namespace Bulk

open Rel.Kernel

/-- No bound on conduction relative to winding current is used here.
The device is given first. Either sign of speed, zero angular coefficients,
and all sufficiently large physical sizes are allowed. -/
theorem any_device (d : Device τ b) :
    d.Ideal ∧
    ∃ D, Window d D ∧ ∀ ρ σ E A : ℝ, 0 < ρ → 0 < σ → 0 < E → 0 < A →
    ∃ T C v : ℝ, 0 < T ∧ 0 ≤ C ∧ 0 < v ∧
    ∀ k ∈ Icc (-v) v, k ≠ 0 → ∃ U > (0:ℝ),
    ∀ c ∈ Icc (52000:ℝ) 52002,
      ∃ x : Zone d.a c 1, ∃ y : Zone d.a c 0.9, Homogeneous x ∧ Homogeneous y ∧
      Reacting x y pulsePermeability d.v d.H ∧
      ∀ perm > (0:ℝ), LaunchJumps x y perm d.v d.H ∧
      ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
        ∃ E₀ B₀ Z F : ℝ, 0 ≤ E₀ ∧ 0 ≤ B₀ ∧ 0 ≤ Z ∧ 0 ≤ F ∧
          ∀ᶠ Λ : ℝ in atTop, ∃ Q, Joint d D ρ σ T E A k C U (SI.light*Λ) Q ∧
            Measured d x y perm α Λ E₀ B₀ Z F U Q := by
  obtain ⟨i,h⟩ := d.ten_seconds
  obtain ⟨D,q⟩ := window d
  refine ⟨i,D,q,?_⟩
  intro ρ σ E A pr ps pE pA
  obtain ⟨T,C,v,o,c,m,a⟩ := whole q pr ps pE pA
  have sc : Tendsto (fun Λ : ℝ => SI.light*Λ) atTop atTop :=
    tendsto_id.const_mul_atTop light_pos
  refine ⟨T,C,v,o,c,m,?_⟩
  intro k hk n
  obtain ⟨U,l,good⟩ := a _ hk n
  refine ⟨U,l,?_⟩
  intro c hc
  obtain ⟨x,y,hx,hy,r,g⟩ := h c hc
  refine ⟨x,y,hx,hy,r,?_⟩
  intro perm he
  obtain ⟨j,b,_⟩ := g perm he
  refine ⟨j,?_⟩
  intro α ha
  obtain ⟨E₀,B₀,Z,F,e,z,f,b',go⟩ := select b ha
  refine ⟨E₀,B₀,Z,F,e,z,f,b',?_⟩
  filter_upwards [go,sc.eventually good] with Λ g w
  obtain ⟨Q,q⟩ := w
  exact ⟨Q,q,g q⟩

end Bulk
end Comparison
end Scale
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
