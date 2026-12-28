/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarTubeIntegral

/-! # Two physical bands compared to the signed column readings -/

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



variable {A : Space → Space}
variable (r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L s angle W C Λ tol)

local instance : IsFiniteMeasure angles := by unfold angles; infer_instance

theorem blur_density (t : ℝ) : Measurable (blur (density r t)) := by
  let k := Function.uncurry (fun t => blur (density r t))
  have m : Measurable k := blur_meas (density_meas r)
  change Measurable (k ∘ (fun x : Space => (t,x)))
  exact m.comp (show Measurable (fun x : Space => (t,x)) by fun_prop)

theorem face_integral (a : PhysicalFace Ψ j) (c : Continuous A) (h : Tracks Ψ j A)
    (R t : ℝ) :
    faceTest Ψ j R Λ (blur (density r t)) A =
      ∫ q, ‖poloidal Ψ j q‖ * meterColumn r R Ψ j q t ∂angles.prod angles := by
  let f (z : BoxPoint) := ⟪blur (density r t) (normalTube Ψ j Λ z),tubeField Ψ j A (0,z.2)⟫
  have m : Measurable (fun z => blur (density r t) (normalTube Ψ j Λ z)) :=
    (blur_density r t).comp (a.smooth_tube Λ).continuous.measurable
  have int : Integrable f (volume.restrict (normalBox R)) :=
    int_pairing m (fun _ => blur_bound (density_le r t) _)
      (normalBox_cont ((a.tubeField_cont c).comp (continuous_const.prodMk continuous_snd)) _)
  change (∫ z in normalBox R, f z) = _
  rw [normalBox_measure] at int ⊢
  rw [integral_prod_symm _ int]
  refine integral_congr_ae (.of_forall fun q => ?_)
  simp only [f,h.weighted a,real_inner_smul_right,integral_const_mul]
  rfl



theorem face_integrable (a : PhysicalFace Ψ j) (R t : ℝ) :
    Integrable (fun q => ‖poloidal Ψ j q‖ * meterColumn r R Ψ j q t) (angles.prod angles) := by
  obtain ⟨B,_,bd⟩ := a.bounded_speed
  have m := (meterColumn_meas r a R).comp
    (show Measurable (fun q : AnglePoint => (q,t)) by fun_prop)
  refine Integrable.of_bound (a.speed.norm.measurable.mul m).aestronglyMeasurable
    (B * (densityCap ε par N L * volume.real (Icc (-R) R))) ?_
  filter_upwards [angles_box] with q h
  rw [norm_mul,norm_norm]
  exact mul_le_mul (bd q h) (meterColumn_bound r a R q t) (norm_nonneg _)
    ((norm_nonneg _).trans (bd q h))

theorem torus_integral (c : Continuous A) (i : Tracks w.Ψ w.i A) (o : Tracks w.Ψ w.o A)
    (R t : ℝ) :
    torusColumns r R t =
      faceTest w.Ψ w.i R Λ (blur (density r t)) A +
      faceTest w.Ψ w.o R Λ (blur (density r t)) A := by
  rw [face_integral r (device_inner w) c i,face_integral r (device_outer w) c o,
    ← integral_add (face_integrable r (device_inner w) R t)
      (face_integrable r (device_outer w) R t)]
  rfl

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
