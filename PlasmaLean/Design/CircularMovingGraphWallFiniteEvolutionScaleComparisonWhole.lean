/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleComparisonJoint

/-! # Fixed physical velocity, both signs, and every sufficiently large length -/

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

theorem whole (d : Window w D) (pr : 0 < ρ) (ps : 0 < σ)
    (pε : 0 < ε) (pη : 0 < η) :
    ∃ T C v : ℝ, 0 < T ∧ 0 ≤ C ∧ 0 < v ∧
      ∀ k ∈ Icc (-v) v, k ≠ 0 → ∃ U > (0:ℝ), ∀ᶠ L : ℝ in atTop,
        ∃ Q, Joint w D ρ σ T ε η k C U L Q := by
  obtain ⟨δ,C,b⟩ := d.bounds
  obtain ⟨T,o,P,h⟩ := Homology.pulses w pr ps
  obtain ⟨u,q,g⟩ := h ε pε η pη
  refine ⟨T,C,u,o,b.nonneg,q,?_⟩
  intro k hk n
  have l := g _ hk n
  obtain ⟨U,a,r⟩ := cost_control l o
  refine ⟨U,a,?_⟩
  filter_upwards [d.deep,eventually_gt_atTop 0,eventually_ge_atTop (10/T),
    eventually_ge_atTop (u*10/δ),r] with L a pl e f z'
  have z : RadialPulse w L ρ σ (L*T) (L^3*ε) ((1+L)*η) (k/L) (path pl (P k)) := by
    apply radial w pl _ (mul_pos (add_pos one_pos pl) pη)
    rwa [mul_div_cancel_left₀ _ (pow_pos pl 3).ne',mul_div_cancel_left₀ _ (add_pos one_pos pl).ne']
  have m : |k| * 10 ≤ L*δ :=
    (mul_le_mul_of_nonneg_right (abs_le.mpr hk) (by norm_num : (0:ℝ) ≤ 10)).trans
      ((div_le_iff₀ b.pos).mp f)
  have y : Box w D ρ σ L (L*T) (L^3*ε) ((1+L)*η) k C (path pl (P k)) :=
    ⟨z,(div_le_iff₀ o).mp e,a,δ,b,m⟩
  exact ⟨_,y,fun _ ht _ hx => Comparison.displacement d y ht hx,P k,pl,l,rfl,z'⟩

end Bulk
end Comparison
end Scale
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
