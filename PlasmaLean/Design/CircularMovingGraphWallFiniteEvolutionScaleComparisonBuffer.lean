/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleComparisonLayer

/-! # A common exceptional set for material motion and the kinetic observation -/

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

variable {M : ℝ} {bad : Set Space}

def Buffer (w : Device τ b) (M L : ℝ) (bad : Set Space) :=
  Cuts.Tube (Inner w) (Plasma w) ∅ (SI.light*23) M L bad

/-- Fix a nonstationary ideal solution at reference scale. At every
sufficiently large length one exceptional set suffices for the entire
ten seconds and all kinetic observations, including both interfaces. -/
theorem layers (h : Homology.Pulse w ρ σ T ε η k P) (a : 0 < T) :
    ∃ C M : ℝ, 0 < C ∧ 0 < M ∧ ∀ᶠ L : ℝ in atTop, 10 ≤ L*T ∧
      ∃ bad, Layer w P C M L bad ∧ Buffer w M L bad := by
  obtain ⟨C,c,g,u⟩ := short_pulse h
  obtain ⟨δ,v,f⟩ := nhds_basis_closedBall.mem_iff.mp u
  let R := max (C*10) (SI.light*23)
  have p : 0 < R := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  obtain ⟨M,m,z⟩ := common_tube (regular_core w.v.dom.inner w.v.dom.ci)
    (regular_core w.v.dom.outer w.v.dom.co) Cuts.empty (by simp) w.v.dom.nested p
  refine ⟨C,M,c,m,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (10/T),
    eventually_ge_atTop (10/δ),z] with L l n b q
  have t := (div_le_iff₀ a).mp n
  obtain ⟨bad,d⟩ := q
  have j : SI.light*23 ≤ R := le_max_right _ _
  refine ⟨t,bad,layer h l c t g ?_ (le_max_left _ _) d,
    d.measurable,d.finite,d.size,(cthickening_mono j _).trans d.inner,
    (cthickening_mono j _).trans d.outer,d.separated⟩
  intro s hs
  have o := zero_lt_one.trans_le l
  apply f
  rw [mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg (inv_nonneg.mpr o.le) hs.1)]
  exact (inv_mul_le_iff₀ o).mpr (hs.2.trans ((div_le_iff₀ v).mp b))

theorem cost_control (h : Homology.Pulse w ρ σ T ε η k P) (a : 0 < T) :
    ∃ K > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ t ∈ Icc (0:ℝ) 10,
      SquareBound (Dilation.back L ⁻¹' w.W) L K (change w L P t) := by
  obtain ⟨C,M,c,m,b⟩ := layers h a
  refine ⟨(2*C)^2*M + (C*10)^2*volume.real w.W,by positivity,?_⟩
  filter_upwards [b] with L l
  obtain ⟨bad,u,_⟩ := l.2
  exact fun _ ht => u.square ht

end Bulk
end Comparison
end Scale
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
