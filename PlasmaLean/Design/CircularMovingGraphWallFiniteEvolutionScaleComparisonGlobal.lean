/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleComparisonWhole

/-! # Global ten-second comparison on a common physical device -/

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

/-- Choose the device and window, the mass densities and tolerances, then
a fixed nonzero physical speed. The mean square bounds in Joint.compare
use U, chosen before the scale and all kinetic inputs. -/
theorem ten_second_whole (τ b η γ : ℝ) (pt : 0 < τ) (pb : 0 < b)
    (pη : 0 < η) (pg : 0 < γ) {width : ℝ} (pw : width ∈ Ioc (0:ℝ) (SI.light*20))
    (minField : ℝ) :
    ∃ d : Device τ b, minField < d.l ∧ d.Ideal ∧
    ∃ D, Window d D ∧ ∀ ρ σ E A : ℝ, 0 < ρ → 0 < σ → 0 < E → 0 < A →
    ∃ T C v : ℝ, 0 < T ∧ 0 ≤ C ∧ 0 < v ∧
    ∀ k ∈ Icc (-v) v, k ≠ 0 → ∃ U > (0:ℝ),
    ∀ θ₀ > (0:ℝ), ∃ θ ∈ Ioc (0:ℝ) θ₀, Stability.Fits d.v θ ∧
    ∀ c ∈ Icc (52000:ℝ) 52002,
      ∃ x : Zone d.a c 1, ∃ y : Zone d.a c 0.9, Homogeneous x ∧ Homogeneous y ∧
      Reacting x y pulsePermeability d.v d.H ∧ LaunchJumps x y Gyro.epsVac d.v d.H ∧
      ∀ α : Fin 6 → ℝ, (∀ i, 0 < α i) → ∀ minD e b' z f u : ℝ,
        0 < e → 0 < b' → 0 < z → 0 < f → 0 < u →
        ∃ tol ∈ Ioc (0:ℝ) 0.001, ∀ᶠ Λ : ℝ in atTop,
          d.Witnesses x y Gyro.epsVac θ width η γ α Λ minD e b' z f u tol ∧
          ∃ Q, Joint d D ρ σ T E A k C U (SI.light*Λ) Q := by
  obtain ⟨d,big,ideal,h⟩ := ten_second_witnesses τ b η γ pt pb pη pg pw minField
  obtain ⟨D,q⟩ := window d
  refine ⟨d,big,ideal,D,q,?_⟩
  intro ρ σ E A pr ps pE pA
  obtain ⟨T,C,v,o,c,m,a⟩ := whole q pr ps pE pA
  have sc : Tendsto (fun Λ : ℝ => SI.light*Λ) atTop atTop :=
    tendsto_id.const_mul_atTop light_pos
  refine ⟨T,C,v,o,c,m,?_⟩
  intro k hk n
  obtain ⟨U,l,good⟩ := a _ hk n
  refine ⟨U,l,?_⟩
  intro θ₀ p
  obtain ⟨θ,b,f,u⟩ := h θ₀ p
  refine ⟨θ,b,f,?_⟩
  intro y hy
  obtain ⟨x,z,j,r,b,g,h⟩ := u y hy
  refine ⟨x,z,j,r,b,g,?_⟩
  intro α pα minD e b' z' f' u' pe pb' pz' pf' pu'
  obtain ⟨tol,w,i⟩ := h α pα minD e b' z' f' u' pe pb' pz' pf' pu'
  exact ⟨tol,w,i.and (sc.eventually good)⟩

end Bulk
end Comparison
end Scale
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
