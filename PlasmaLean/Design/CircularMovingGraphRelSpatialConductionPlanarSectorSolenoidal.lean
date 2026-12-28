/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorQuadratic

/-! # Zero signed normal flux of the unweighted meridional detector -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

open Pulse Pulse.Discrepancy Pulse.Discrepancy.Rays Pulse.Discrepancy.Rays.Maxwell
open Column.Sheet CoilControl MaxwellGroup RelBackground
open Rel.Transfer (Sensors)
open Spatial
variable {τ b c ε P₀ R₀ N Q Λ tol : ℝ} {s : Sensors}
    {w : Device τ b} {x : Zone w.a c 1} {y : Zone w.a c 0.9}
    {W : Set Space} {Ψ : Space ≃ₜ Space} {j : CurvedFace} {q : AnglePoint}


variable {amp scale budget : ℕ → ℝ} {α : Fin 6 → ℝ}
    {d₀ : 0 ≤ par.A + 10*N} {F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}


open Forms Vacuum Design.RationalStellarator Rotation
open scoped NNReal
open PhaseData Fields.QSRank CurvedFace CoilControl.SmoothBoundary
variable {ρ : ℝ} {A B J : Space → Space}

theorem longitude_div {x : Space} (h : x ∈ domain) : fieldDiv longitudeField x = 0 := by
  have a : HasFDerivAt (fun z : Space => z 0) (EuclideanSpace.proj 0 : Space →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj 0 : Space →L[ℝ] ℝ).hasFDerivAt
  have b : HasFDerivAt (fun z : Space => z 1) (EuclideanSpace.proj 1 : Space →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj 1 : Space →L[ℝ] ℝ).hasFDerivAt
  have z : 0 < r2 x := h
  have r := (hasDerivAt_inv z.ne').comp_hasFDerivAt x ((a.pow 2).add (b.pow 2))
  have d (i : Fin 3) : (fderiv ℝ longitudeField x (coordVec i)) i =
      fderiv ℝ (fun y => (r2 y)⁻¹ * (y 0 * coordVec i 1 - y 1 * coordVec i 0)) x
        (coordVec i) := by
    have eq : (fun y => (r2 y)⁻¹ * (y 0 * coordVec i 1 - y 1 * coordVec i 0)) =
        (EuclideanSpace.proj i : Space →L[ℝ] ℝ) ∘ longitudeField := by
      funext y
      rw [← longitude_dir]
      simp [coordVec]
    rw [eq,fderiv_comp x (ContinuousLinearMap.differentiableAt _)
      ((longitude_smooth h).differentiableAt (by norm_num)),ContinuousLinearMap.fderiv]
    rfl
  have e (i : Fin 3) := (r.mul
    ((a.mul_const (coordVec i 1)).sub (b.mul_const (coordVec i 0)))).fderiv
  simp only [fieldDiv,divOp,d,Fin.sum_univ_three]
  have g (i : Fin 3) : fderiv ℝ
      (fun y => (r2 y)⁻¹ * (y 0 * coordVec i 1 - y 1 * coordVec i 0)) x = _ := e i
  simp only [g]
  simp [coordVec]
  ring

namespace BodyMask
variable (m : BodyMask w)

/-- Compact C² longitudinal extension, with zero divergence throughout
the physical body and a neighborhood of it. -/
def angularField (x : Space) := m.m x • longitudeField x

theorem angular_smooth : ContDiff ℝ 2 m.angularField := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases h : x ∈ domain
  · exact (m.smooth.contDiffAt.smul (longitude_smooth h)).of_le (by norm_num)
  refine (contDiffAt_const (c := (0:Space))).congr_of_eventuallyEq ?_
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (show x ∉ tsupport m.m from
    fun k => h (m.support k).2)] with y hy
  simp [angularField,show m.m y = 0 from hy]

theorem angular_extension {x : Space} (h : x ∈ closure (core w.v.S w.v.w)) :
    m.angularField x = longitudeField x ∧ fieldDiv m.angularField x = 0 := by
  have e : m.angularField =ᶠ[𝓝 x] longitudeField := by
    filter_upwards [m.one x (self_subset_cthickening _ h)] with y a
    rw [angularField,a,one_smul]
  refine ⟨e.self_of_nhds,?_⟩
  rw [fieldDiv,e.fderiv_eq]
  exact longitude_div (body_axial w.v h)

end BodyMask

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
