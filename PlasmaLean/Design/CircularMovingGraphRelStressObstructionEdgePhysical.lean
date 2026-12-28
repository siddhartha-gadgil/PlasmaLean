/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStressObstructionEdgeCurrent

/-! # The physical fast and thermal channels give the detector rate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

open Rel.Kernel Rel.Kernel.Local.Reaction Spatial
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

namespace StressObstruction

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {W : Set Space}

open MaxwellGroup Column MeteredRun

variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)

variable {κ : ℝ} {X : Space} {J : ℝ → Space → Space}
    (pκ : 0 < κ) (flux : ∀ t z Y, ⟪Y,J t z⟫ = κ * r.stressSI t X Y z)

include flux in
/-- In physical coordinates the virial rate depends on mixed stress
balances in exactly the three basis directions. -/
theorem physical_rate (op : IsOpen W) (mh : Measurable H) (he : 0 < ε)
    (sg : ∀ D, Sample.Singular D rate) {g : Space → ℝ}
    (cg : ContDiff ℝ ∞ g) (kg : HasCompactSupport g)
    (s : tsupport g ⊆ Dilation.back (SI.light*Λ) ⁻¹' W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0:ℝ) 10, ∀ u ∈ Icc (0:ℝ) 10,
      ‖testFlux g J u - testFlux g J t‖ ≤ C * |u-t| := by
  have o := op.preimage (show Continuous (Dilation.back (SI.light*Λ)) by
    unfold Dilation.back; fun_prop)
  choose m ρ S j b q using fun i => entry_balance r op mh he sg X (axes i)
  let w := κ/(10^20/pressureUnit)
  have f : ∀ i t x, ⟪axes i,J t x⟫ = w * ρ i t x := by
    intro i t x
    rw [flux,q,← mul_assoc,show w*(10^20/pressureUnit) = κ from
      div_mul_cancel₀ _ (div_pos (by norm_num) unit_positive).ne']
  let h (i : Fin 3) (x : Space) := fderiv ℝ g x (axes i)
  let C := ‖w‖ * ∑ i, ((∫ x, ‖h i x‖ * m i) + ∫ x, ‖fderiv ℝ (h i) x‖ * m i)
  have p : 0 ≤ C := by
    refine mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun i _ => ?_)
    exact add_nonneg (integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (b i).pos)
      (integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (b i).pos)
  exact ⟨C,p,fun _ ht _ hu => virial_rate o.measurableSet cg kg s b f hu ht⟩

end StressObstruction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
