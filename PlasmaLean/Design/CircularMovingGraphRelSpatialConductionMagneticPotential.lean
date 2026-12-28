/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionMagneticLift
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionMagneticOscillation

/-! # Local slope control of an angular potential on the physical surface -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Conduction
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic

open Metric Axis

open Real CoilControl.SmoothBoundary Fields.QSRank

variable {A b : ℝ → ℝ → ℝ} {g : AnglePoint → ℝ} {M : ℝ}

/-- Extend a chosen local branch with exactly the prescribed ambient
differential. Only agreement on the surface is relevant. -/
theorem extend_potential (o : EmbeddedTorus A b) (q : AnglePoint)
    (v : Space →L[ℝ] ℝ) (dg : HasFDerivAt g (v.comp (fderiv ℝ (torusMap A b) q)) q) :
    ∃ F : Space → ℝ, F (torusMap A b q) = g q ∧ HasFDerivAt F v (torusMap A b q) ∧
      ∀ᶠ w in 𝓝 (torusMap A b q), w ∈ range (torusMap A b) →
        ∃ u, torusMap A b u = w ∧ F w = g u := by
  let K := torusMap A b
  obtain ⟨H,hq,dH,near⟩ := lift_patch o q
  let G := g - v ∘ K
  have dK := (o.toPeriodicC2Torus.contDiff_torusMap.differentiable (by norm_num) q).hasFDerivAt
  have z : HasFDerivAt G (0 : AnglePoint →L[ℝ] ℝ) q := by
    simpa only [sub_self] using dg.sub (v.hasFDerivAt.comp q dK)
  have c : HasFDerivAt (G ∘ H) (0 : Space →L[ℝ] ℝ) (K q) := by
    have u : HasFDerivAt G (0 : AnglePoint →L[ℝ] ℝ) (H (K q)) := hq.symm ▸ z
    simpa only [ContinuousLinearMap.zero_comp] using u.comp (K q) dH.hasFDerivAt
  refine ⟨G ∘ H + v,?_,?_,?_⟩
  · simp only [G,K,Pi.add_apply,Function.comp_apply,hq,Pi.sub_apply,sub_add_cancel]
  · simpa only [zero_add] using c.add v.hasFDerivAt
  filter_upwards [near] with w e hw
  refine ⟨H w,e hw,?_⟩
  simp only [G,K,Pi.add_apply,Function.comp_apply,Pi.sub_apply,e hw,sub_add_cancel]

/-- Ambient control of a real branch gives a local one-point slope
bound on any descended function that contracts branch distances. -/
theorem potential_slope (o : EmbeddedTorus A b) (q : AnglePoint)
    (v : Space →L[ℝ] ℝ) (dg : HasFDerivAt g (v.comp (fderiv ℝ (torusMap A b) q)) q)
    (pm : 0 < M) (small : ‖v‖ ≤ M)
    {f : Space → ℝ} (contract : ∀ p, |f (torusMap A b p) - f (torusMap A b q)| ≤ |g p - g q|) :
    ∀ᶠ w in 𝓝 (torusMap A b q), w ∈ range (torusMap A b) →
      |f w - f (torusMap A b q)| ≤ 2*M * dist w (torusMap A b q) := by
  obtain ⟨F,e,d,k⟩ := extend_potential o q v dg
  filter_upwards [k,d.isLittleO.def pm] with w h r hw
  obtain ⟨p,rfl,hp⟩ := h hw
  rw [dist_eq_norm]
  refine (contract p).trans ?_
  rw [← hp,← e,← Real.norm_eq_abs]
  have a := (v.le_opNorm (torusMap A b p - torusMap A b q)).trans
    (mul_le_mul_of_nonneg_right small (norm_nonneg _))
  refine (norm_le_norm_sub_add _ (v (torusMap A b p - torusMap A b q))).trans ?_
  linarith only [a,r]

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
