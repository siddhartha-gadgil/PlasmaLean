/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularShellPotentialAnalytic

/-! # Analytic potential and periods on embedded vacuum tori -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

theorem shell_potential {R z : ℝ → ℝ → ℝ} {V : Set Space} {B : Space → Space} {b : ℝ}
    (emb : EmbeddedTorus R z) (ak : AnalyticOnNhd ℝ (torusMap R z) univ)
    (sub : range (torusMap R z) ⊆ V) (vac : VacuumField V B)
    (mer : Stress.meridional (torusMap R z) B 0 = b) :
    ∃ (F : Plane → ℝ) (c : ℝ), AnalyticOnNhd ℝ F univ ∧
      (∀ x y, F (x+2*π,y) = F (x,y)+b) ∧
      (∀ x y, F (x,y+2*π) = F (x,y)+2*π*c) ∧
      ∀ q v, inner ℝ (B (torusMap R z q)) (fderiv ℝ (torusMap R z) q v) = fderiv ℝ F q v := by
  have m (q) := sub (mem_range_self q)
  have cb (q) := (vac.analyticOnNhd _ (m q)).continuousAt
  have tor := emb.toPeriodicC2Torus
  obtain ⟨F,d⟩ := tor.exists_torusPotential vac.isOpen
    (vac.contDiffOn.of_le (by norm_num)) vac.curl_eq_zero m
  refine ⟨F,toroidalPeriod B R z 0/(2*π),analytic_primitive d ?_,?_,?_,?_⟩
  · have ab : AnalyticOnNhd ℝ (B ∘ torusMap R z) univ :=
      fun q hq => (vac.analyticOnNhd _ (m q)).comp (ak q hq)
    have cm : ContDiff ℝ ⊤ (fun q => innerSL ℝ (B (torusMap R z q))) :=
      (innerSL ℝ (E := Space)).contDiff.comp ab.contDiff
    have dk : ContDiff ℝ ⊤ (fderiv ℝ (torusMap R z)) := ak.fderiv.contDiff
    exact fun _ _ => (cm.clm_comp dk).contDiffAt.analyticAt
  · intro x y
    rw [← mer]
    exact tor.torusPotential_add_θ cb d x y 0
  · intro x y
    rw [mul_div_cancel₀ _ two_pi_pos.ne']
    exact tor.torusPotential_add_φ cb d x y 0
  · intro q v
    rw [(d q).fderiv]
    rfl

end Persist
end PlasmaLean.Circular.Construction.Flow
