/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorNormals

/-! # Aperture-independent coarea bounds for the normal current correction -/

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

theorem SectorProfile.tube_mass (p : SectorProfile ρ) (β : ℝ) :
    IntegrableOn (fun z : BoxPoint => p.angular β z.2.2) (normalBox 13) ∧
    (∫ z in normalBox 13, p.angular β z.2.2) = 26 * (2*π) := by
  have k := (p.angular_integrable β).comp_snd angles
  have l := k.comp_snd (volume.restrict (Icc (-13:ℝ) 13))
  rw [IntegrableOn,normalBox_measure]
  refine ⟨l,?_⟩
  have μ : angles.real univ = 2*π := by
    rw [angles,Measure.real,Measure.restrict_apply_univ,← Measure.real,
      Real.volume_real_Ioc,sub_zero,max_eq_left two_pi_pos.le]
  simp only [integral_prod _ l,integral_prod _ k,p.angular_mass]
  rw [integral_const (μ:=angles),μ,smul_eq_mul,mul_one,setIntegral_const,smul_eq_mul,Real.volume_real_Icc]
  norm_num

/-- Cost in the two surface coordinates is independent of the profile's
pointwise maximum. It uses its unit angular mass instead. -/
theorem normal_face_bound (f : PhysicalFace Ψ j) (p : SectorProfile ρ) (β : ℝ)
    (trace : ∀ q, tubeField Ψ j A (0,q) =
      (p.angular β q.2 * normalFlux Ψ j q) • outward Ψ j q)
    (nn : 0 ≤ C) (bd : ∀ z, ‖J z‖ ≤ C) {K : ℝ}
    (flux : ∀ q ∈ angularBox, |normalFlux Ψ j q| ≤ K) (Λ : ℝ) :
    |faceTest Ψ j 13 Λ J A| ≤ C*K * (26*(2*π)) := by
  obtain ⟨u,v⟩ := p.tube_mass β
  rw [← v,← integral_const_mul,faceTest,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (u.integrable.const_mul (C*K)) ?_
  filter_upwards [ae_restrict_mem (normalBox_meas 13)] with z h
  apply (norm_inner_le_norm _ _).trans
  apply (mul_le_mul_of_nonneg_right (bd _) (norm_nonneg _)).trans
  rw [trace,norm_smul,f.norm_out,mul_one,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (show 0 ≤ p.angular β z.2.2 from p.nonneg _),mul_assoc,mul_comm K]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (flux _ (turnBox_sub h.2)) (p.nonneg _)) nn

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
