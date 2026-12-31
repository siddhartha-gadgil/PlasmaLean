/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetFullCube

/-! # Passage through the triangular exposure integral at arbitrary infinite coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Wave
open Onset
variable {K t : ℝ} {Z : Species.Phase → ℝ}


open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior
open Average
namespace Release
variable {a : Fin 6 → ℝ} {K₀ C : ℝ} {H : Species.Phase → ℝ}

open Onset.Exposure
namespace Spectral
open Discrepancy.Comparison
variable {X Y : ℝ → Species.Phase → ℝ} {T γ δ R : ℝ}
  {Z : ℝ → PhaseHilbert} {a : Spectrum}

namespace Full
variable {A : Fin 6 → ℝ≥0∞} {k : Mode}
variable {Aₙ : ℕ → Fin 6 → ℝ≥0∞} {Zₙ : ℕ → ℝ → PhaseHilbert} {q : ℝ}

theorem pass_cube (h : Tendsto Aₙ atTop (𝓝 A))
    (u : ∀ n, ContinuousOn (Zₙ n) (Ici 0))
    (k : ∀ n, ∀ t ∈ Ioc (0:ℝ) 1, ‖Zₙ n t‖ ≤ R)
    (g : ∀ t ∈ Ioc (0:ℝ) 1, Tendsto (fun n => Zₙ n t) atTop (𝓝 (Z t)))
    (p : s ∈ Ioc (0:ℝ) 1) :
    Tendsto (fun n => (decode (Aₙ n)).applyTo q L (Zₙ n) s) atTop
      (𝓝 ((decode A).applyTo q L Z s)) := by
  unfold Spectrum.applyTo
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖Exposure.current q L‖ * R) ?_ ?_ ?_ ?_
  · intro n
    exact (Spectrum.integrable _ _ (L:=L) ((u n).mono Icc_subset_Ici_self)).aestronglyMeasurable
  · exact integrableOn_const measure_Ioc_lt_top.ne
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t v
    exact (Spectrum.kernel_contract _ _ _ _ _).trans
      (mul_le_mul_of_nonneg_left (k _ t ⟨v.1,v.2.trans p.2⟩) (norm_nonneg _))
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae
    (show ∀ᵐ u ∂volume, u ≠ s by rw [ae_iff]; simp)] with t v j
  exact (Exposure.current q L).continuous.continuousAt.tendsto.comp
    (Spectrum.joint_limit _ _ (fun z =>
      (multiplier_cube (sub_pos.mpr (lt_of_le_of_ne v.2 j)) z).continuousAt.tendsto.comp h)
      (g t ⟨v.1,v.2.trans p.2⟩))

theorem term_cube (h : Tendsto Aₙ atTop (𝓝 A))
    (u : ∀ n, ContinuousOn (Zₙ n) (Ici 0))
    (k : ∀ n, ∀ t ∈ Ioc (0:ℝ) 1, ‖Zₙ n t‖ ≤ R)
    (g : ∀ t ∈ Ioc (0:ℝ) 1, Tendsto (fun n => Zₙ n t) atTop (𝓝 (Z t))) :
    Tendsto (fun n => term (decode (Aₙ n)) q L (Zₙ n)) atTop
      (𝓝 (term (decode A) q L Z)) := by
  apply Tendsto.neg
  let C := ‖Exposure.current q L‖ * R
  have l : 0 ≤ C := mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (k 0 1 ⟨zero_lt_one,le_rfl⟩))
  refine tendsto_integral_of_dominated_convergence (fun _ => C) ?_ ?_ ?_ ?_
  · intro n
    have c := (slope_cont (decode (Aₙ n)) q L (u n)).mono
      (show Icc (0:ℝ) 1 ⊆ Ici 0 from Icc_subset_Ici_self)
    exact (c.integrableOn_Icc.mono_set Ioc_subset_Icc_self).aestronglyMeasurable
  · exact integrableOn_const measure_Ioc_lt_top.ne
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s m
    unfold Spectrum.applyTo
    refine (norm_integral_le_of_norm_le
      (integrableOn_const (C:=C) measure_Ioc_lt_top.ne) ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t v
      exact (Spectrum.kernel_contract _ _ _ _ _).trans
        (mul_le_mul_of_nonneg_left (k _ t ⟨v.1,v.2.trans m.2⟩) (norm_nonneg _))
    rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le m.1.le,sub_zero]
    exact mul_le_of_le_one_left l m.2
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t v
  exact pass_cube h u k g v

end Full
end Spectral

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
