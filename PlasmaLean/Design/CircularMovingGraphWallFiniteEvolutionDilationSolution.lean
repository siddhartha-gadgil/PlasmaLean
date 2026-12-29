/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDilationEnergy

/-! # Dilation covariance of nonlinear two-material solutions -/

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

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths}

variable {a T S : ℝ} {I' : Set ℝ}

theorem test_dilate_iff (a t : ℝ) (X Z L : Space → Space) :
    Test v W (m.dilate a) t X Z L ↔ Test v W m (a*t) X Z L :=
  ⟨fun e => ⟨e.inner,e.shell,e.gap,e.firstTrace,e.lastTrace,e.wall⟩,
    fun e => ⟨e.inner,e.shell,e.gap,e.firstTrace,e.lastTrace,e.wall⟩⟩

theorem momentum_dilate_iff (ha : a ≠ 0) :
    Momentum v W μ p q (ρ/a^2) (σ/a^2) γ (m.dilate a) t Y ↔
      Momentum v W μ p q ρ σ γ m (a*t) Y := by
  simp only [Momentum,test_dilate_iff]
  simp only [Paths.dilate,spatialWork_dilate ha,dilate]

theorem equations_dilate_iff (ha : a ≠ 0) :
    Equations v H W μ p q (ρ/a^2) (σ/a^2) γ (m.dilate a) t ↔
      Equations v H W μ p q ρ σ γ m (a*t) := by
  simp only [Equations,momentum_dilate_iff ha]
  rfl

/-- The same spatial configurations solve the full moving-chart
equations on any time set mapping into the original one. Both material
reference densities change. The instantaneous vacuum field can be reused. -/
theorem Solution.dilate (h : Solution v H W μ p q ρ σ γ m I) (ha : a ≠ 0)
    (i : MapsTo (fun t => a*t) I' I) :
    Solution v H W μ p q (ρ/a^2) (σ/a^2) γ (m.dilate a) I' :=
  ⟨h.motion.dilate a i,h.launch.dilate a,div_pos h.innerMass (sq_pos_of_ne_zero ha),
    div_pos h.shellMass (sq_pos_of_ne_zero ha),h.adiabatic,
    fun _ ht => (equations_dilate_iff ha).mpr (h.equations _ (i ht))⟩

theorem solution_dilate_iff (ha : a ≠ 0)
    (i : MapsTo (fun t => a*t) I' I) (r : MapsTo (fun t => a⁻¹*t) I I') :
    Solution v H W μ p q (ρ/a^2) (σ/a^2) γ (m.dilate a) I' ↔
      Solution v H W μ p q ρ σ γ m I := by
  refine ⟨fun h => ?_,fun h => h.dilate ha i⟩
  have e := h.dilate (inv_ne_zero ha) r
  rw [Paths.dilate_mul,mul_inv_cancel₀ ha,Paths.dilate_one,
    show ρ/a^2/a⁻¹^2 = ρ by field_simp,show σ/a^2/a⁻¹^2 = σ by field_simp] at e
  exact e

theorem mapsTo_duration (pt : 0 < T) (ps : 0 < S) :
    MapsTo (fun t => T/S*t) (Icc 0 S) (Icc 0 T) := by
  intro t ht
  refine ⟨mul_nonneg (div_pos pt ps).le ht.1,?_⟩
  exact (mul_le_mul_of_nonneg_left ht.2 (div_pos pt ps).le).trans_eq (div_mul_cancel₀ T ps.ne')

/-- Every positive duration is attained at the expense of rescaling the
two reference densities by the same factor. The whole path is traversed. -/
theorem solution_duration_iff (pt : 0 < T) (ps : 0 < S) :
    Solution v H W μ p q (ρ/(T/S)^2) (σ/(T/S)^2) γ (m.dilate (T/S)) (Icc 0 S) ↔
      Solution v H W μ p q ρ σ γ m (Icc 0 T) :=
  solution_dilate_iff (div_pos pt ps).ne' (mapsTo_duration pt ps)
    (by rw [inv_div]; exact mapsTo_duration ps pt)

theorem Solution.duration (h : Solution v H W μ p q ρ σ γ m (Icc 0 T))
    (pt : 0 < T) (ps : 0 < S) :
    Solution v H W μ p q (ρ/(T/S)^2) (σ/(T/S)^2) γ (m.dilate (T/S)) (Icc 0 S) :=
  (solution_duration_iff pt ps).mpr h

theorem duration_endpoint (R : ℝ → Space ≃ₜ Space) (T : ℝ) (ps : 0 < S) :
    dilate (T/S) R S = R T := by rw [dilate,div_mul_cancel₀ _ ps.ne']

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
