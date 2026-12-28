/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorSupport

/-! # The electric polarization difference of raw and corrected sector currents -/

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

theorem volume_test_sub (pl : 0 < Λ) (m : Measurable J) (b : ∀ z, ‖J z‖ ≤ C)
    (u : Integrable A) (v : Integrable B) :
    volumeTest Λ J (A-B) = volumeTest Λ J A - volumeTest Λ J B := by
  have iu : Integrable (fun x => A (Dilation.back Λ x)) := u.comp_smul (inv_ne_zero pl.ne')
  have iv : Integrable (fun x => B (Dilation.back Λ x)) := v.comp_smul (inv_ne_zero pl.ne')
  simp only [volumeTest,Pi.sub_apply,inner_sub_right,
    integral_sub (int_pairing m b iu) (int_pairing m b iv),mul_sub]

namespace BodyMask
variable (m : BodyMask w) (p : SectorProfile ρ) (θ : ℝ) (a : MeridionalForm w)

/-- Gradient of the compact sector potential, in reference coordinates. -/
def correction := gradient (m.potential p θ a)

theorem correction_sub : m.correction p θ a = m.raw p θ - m.corrected p θ a := by
  rw [corrected,sub_sub_cancel,correction]

theorem correction_reference :
    Reference w.v w.W (m.correction p θ a) (m.correction p θ a) m.δ := by
  have d := m.raw_reference p θ
  have f := m.corrected_reference p θ a
  refine ⟨?_,?_,?_,?_⟩
  · rw [correction_sub]
    exact d.regular.sub f.regular
  · rw [correction_sub]
    exact d.compact.sub f.compact
  · intro x hx
    rw [correction_sub,Pi.sub_apply,d.supp _ hx,f.supp _ hx,sub_zero]
  intro x _
  exact ⟨rfl,QSLinear.curlOp_fderiv_gradient
    (((m.potential_regular p θ a).contDiffAt (x:=x)).of_le (by norm_num))⟩

variable (r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L s angle w.W C Λ tol)

theorem current_split (pe : 0 < ε) (pl : 0 < Λ) (i : Fin w.n) (t : ℝ) :
    detectorRatio r (m.correction p θ a) i t =
      detectorRatio r (m.raw p θ) i t - detectorRatio r (m.corrected p θ a) i t := by
  have d := m.raw_reference p θ
  have f := m.corrected_reference p θ a
  simp only [detector_eq r _ pe pl,correction_sub,
    volume_test_sub pl (density_at r t) (density_le r t)
      (d.regular.continuous.integrable_of_hasCompactSupport d.compact)
      (f.regular.continuous.integrable_of_hasCompactSupport f.compact),mul_sub]

end BodyMask

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
