/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorEnvelope

/-! # The absolute normal flux controls a localized meridian integral -/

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

local instance : IsFiniteMeasure angles := by unfold angles; infer_instance
variable (p : SectorProfile ρ) (β : ℝ)

def normalWeight (Ψ : Space ≃ₜ Space) (j : CurvedFace) (q : AnglePoint) :=
  p.angular β q.2 * normalFlux Ψ j q

theorem normal_weight (f : PhysicalFace Ψ j) (ax : ∀ q, movedPoint Ψ j q ∈ domain)
    {K : ℝ} (b : ∀ q ∈ angularBox, |normalFlux Ψ j q| ≤ K) :
    Integrable (normalWeight p β Ψ j) (angles.prod angles) ∧
    (∫ q, |normalWeight p β Ψ j q| ∂angles.prod angles) ≤ (2*π)*K := by
  have c := ((p.angular_cont β).comp continuous_snd).mul (normalFlux_cont f ax)
  have a := (p.angular_integrable β).comp_snd angles
  have u := a.mul_const K
  have bd : ∀ᵐ q ∂angles.prod angles, ‖normalWeight p β Ψ j q‖ ≤ p.angular β q.2 * K := by
    filter_upwards [angles_box] with q h
    rw [normalWeight,Real.norm_eq_abs,abs_mul,
      abs_of_nonneg (show 0 ≤ p.angular β q.2 from p.nonneg _)]
    exact mul_le_mul_of_nonneg_left (b q h) (p.nonneg _)
  have v : Integrable (normalWeight p β Ψ j) (angles.prod angles) :=
    u.mono' c.aestronglyMeasurable bd
  refine ⟨v,(integral_mono_ae v.norm u bd).trans_eq ?_⟩
  have μ : angles.real univ = 2*π := by
    rw [angles,Measure.real,Measure.restrict_apply_univ,← Measure.real,Real.volume_real_Ioc,
      sub_zero,max_eq_left two_pi_pos.le]
  rw [integral_mul_const]
  simp only [integral_prod _ a,p.angular_mass,integral_const,μ,smul_eq_mul,mul_one]

variable (r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L s angle W C Λ tol)

theorem normal_face_eq (f : PhysicalFace Ψ j) (c : Continuous A)
    (trace : ∀ q, tubeField Ψ j A (0,q) =
      (p.angular β q.2 * normalFlux Ψ j q) • outward Ψ j q)
    (R t : ℝ) :
    faceTest Ψ j R Λ (blur (density r t)) A =
      ∫ q, normalWeight p β Ψ j q * normalColumn r R Ψ j q t ∂angles.prod angles := by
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
