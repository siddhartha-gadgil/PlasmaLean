/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorDifferences

/-! # Normal currents tested against a zero-mean geometric weight -/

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


variable {A : Space → Space} {B : AnglePoint → ℝ} {K : ℝ}
local instance : IsFiniteMeasure angles := by unfold angles; infer_instance

theorem angular_bound (c : Continuous B) :
    ∃ K ≥ (0:ℝ), ∀ q ∈ angularBox, |B q| ≤ K := by
  obtain ⟨K,k⟩ := angularBox_compact.exists_bound_of_continuousOn c.continuousOn
  exact ⟨max K 0,le_max_right _ _,fun q h => (k q h).trans (le_max_left _ _)⟩

theorem angular_int (c : Continuous B) : Integrable B (angles.prod angles) := by
  obtain ⟨K,_,k⟩ := angular_bound c
  exact Integrable.of_bound c.aestronglyMeasurable K (angles_box.mono fun q h => k q h)

theorem normal_residual_eq
    (r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L s angle W C Λ tol)
    (f : PhysicalFace Ψ j) (c : Continuous A) (b : Continuous B)
    (trace : ∀ q, tubeField Ψ j A (0,q) = B q • outward Ψ j q)
    (zero : (∫ q, B q ∂angles.prod angles) = 0) (R t : ℝ) :
    faceTest Ψ j R Λ (blur (density r t)) A =
      ∫ q, B q * normalDifference r R Ψ j q t ∂angles.prod angles := by
  have k := (normalColumn_meas r f R).comp
    (show Measurable (fun q : AnglePoint => (q,t)) by fun_prop)
  have l : Integrable (fun q => B q * normalColumn r R Ψ j q t) (angles.prod angles) :=
    (angular_int b).mul_bdd k.aestronglyMeasurable (.of_forall (fun q => normalColumn_bound r f R q t))
  simp only [normalDifference,mul_sub]
  rw [integral_sub l ((angular_int b).mul_const _),integral_mul_const,zero,zero_mul,sub_zero]
  let g (z : BoxPoint) := ⟪blur (density r t) (normalTube Ψ j Λ z),tubeField Ψ j A (0,z.2)⟫
  have m : Measurable (fun z => blur (density r t) (normalTube Ψ j Λ z)) :=
    (blur_density r t).comp (f.smooth_tube Λ).continuous.measurable
  have int : Integrable g (volume.restrict (normalBox R)) :=
    int_pairing m (fun _ => blur_bound (density_le r t) _)
      (normalBox_cont ((f.tubeField_cont c).comp (continuous_const.prodMk continuous_snd)) _)
  change (∫ z in normalBox R, g z) = _
  rw [normalBox_measure] at int ⊢
  rw [integral_prod_symm _ int]
  refine integral_congr_ae (.of_forall fun q => ?_)
  simp only [g,trace,real_inner_smul_right,integral_const_mul]
  rfl

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
