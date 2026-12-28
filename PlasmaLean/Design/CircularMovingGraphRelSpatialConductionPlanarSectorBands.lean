/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorIntegrated

/-! # Pullback of the weighted current readings to the two tubes -/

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


variable {ρ : ℝ} (p : SectorProfile ρ) (β γ : ℝ)
variable {A B : Space → Space}
variable (r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L s angle W C Λ tol)

local instance : IsFiniteMeasure angles := by unfold angles; infer_instance

theorem weighted_face_integral (a : PhysicalFace Ψ j) (c : Continuous A) (h : Tracks Ψ j B)
    (tr : ∀ q, A (movedPoint Ψ j q) = p.angular β q.2 • B (movedPoint Ψ j q))
    (R t : ℝ) :
    faceTest Ψ j R Λ (blur (density r t)) A =
      ∫ q, sectorSpeed p β Ψ j q * meterColumn r R Ψ j q t ∂angles.prod angles := by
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
  have d : tubeField Ψ j A (0,q) = sectorSpeed p β Ψ j q • secondAxis Ψ j q := by
    rw [sectorSpeed,← smul_smul,← h.weighted a,tubeField,tubeField,normalTube_base,tr,smul_comm]
  simp only [f,d,real_inner_smul_right,integral_const_mul]
  rfl



theorem weighted_face_integrable (a : PhysicalFace Ψ j) (R t : ℝ) :
    Integrable (fun q => sectorSpeed p β Ψ j q * meterColumn r R Ψ j q t) (angles.prod angles) := by
  obtain ⟨B,_,bd⟩ := sectorSpeed_bound p β a
  have m := (meterColumn_meas r a R).comp
    (show Measurable (fun q : AnglePoint => (q,t)) by fun_prop)
  refine Integrable.of_bound ((sectorSpeed_cont p β a).measurable.mul m).aestronglyMeasurable
    (B * (densityCap ε par N L * volume.real (Icc (-R) R))) ?_
  filter_upwards [angles_box] with q h
  have z := sectorSpeed_nonneg p β Ψ j q
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg z]
  exact mul_le_mul (bd q h) (meterColumn_bound r a R q t) (norm_nonneg _)
    (z.trans (bd q h))

theorem sector_integral (c : Continuous A) (i : Tracks w.Ψ w.i B) (o : Tracks w.Ψ w.o B)
    (it : ∀ q, A (movedPoint w.Ψ w.i q) = p.angular β q.2 • B (movedPoint w.Ψ w.i q))
    (ot : ∀ q, A (movedPoint w.Ψ w.o q) = p.angular γ q.2 • B (movedPoint w.Ψ w.o q))
    (R t : ℝ) :
    sectorSum p β γ r R t =
      faceTest w.Ψ w.i R Λ (blur (density r t)) A +
      faceTest w.Ψ w.o R Λ (blur (density r t)) A := by
  rw [weighted_face_integral p β r (device_inner w) c i it,
    weighted_face_integral p γ r (device_outer w) c o ot,
    ← integral_add (weighted_face_integrable p β r (device_inner w) R t)
      (weighted_face_integrable p γ r (device_outer w) R t)]
  rfl

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
