/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPeaksKinetic
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpReadings

/-! # A single peak budget for both current measurements -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Sections

variable {T t u h b M Z z : ℝ}


open PlanarResponse.Opening

variable {τ β c ε P₀ R₀ N Q L C Λ tol : ℝ}
    {w : Device τ β} {X : Rel.Kernel.Zone w.a c 1} {Y : Rel.Kernel.Zone w.a c 0.9}
    {par : Parameters} {s : Sensors} {angle : Fin 6 → ℝ → ℝ}
    {W : Set Space}
    {r : MeteredRun w.v w.H X Y ε par P₀ R₀ N Q L s angle W C Λ tol}

open Spatial

variable {K A : ℝ}

variable {δ ρ B η : ℝ} {κ : ℝ≥0}

theorem Peak.tighten (p : Peak r z K) (law : Law r M z) (pk : 0 ≤ K) :
    Law r K z := by
  refine ⟨law.integrable,law.primitive,law.derivative,p,?_⟩
  have b := norm_setIntegral_le_of_norm_le_const (μ:=volume)
    (s:=Ioc (0:ℝ) 10) measure_Ioc_lt_top (f:=fun t => ‖sectionCurrent r z t‖) (C:=K)
    (fun t h => by rw [norm_norm,Real.norm_eq_abs]
                   exact p.closed law pk (Ioc_subset_Icc_self h))
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _)),Real.volume_real_Ioc] at b
  norm_num at b
  simpa only [Real.norm_eq_abs,mul_comm K] using b

open Flights GraphMetric.Dilation

/-- One current budget in amperes controls two families of readings. On
every fixed cut it bounds the canonical flux derivative and every interval
transfer per unit time. At each fixed time it also bounds the kinetic
current for almost every cut, with no uniform exceptional set asserted. -/
def PeakReadings (r : MeteredRun w.v w.H X Y ε par P₀ R₀ N Q L s angle W C Λ tol)
    (η : ℝ) : Prop :=
  ∃ I ≥ (0:ℝ), I < η * |linkedSI w ε Λ| ∧
    (∀ z ∈ Ioo (-SI.light) SI.light, Law r I z ∧
      (∀ t ∈ Icc (0:ℝ) 10, |sectionCurrent r z t| ≤ I) ∧
      ∀ t ∈ Icc (0:ℝ) 10, ∀ u ∈ Icc (0:ℝ) 10, t ≤ u →
        |sharpFlux r t z - sharpFlux r u z| ≤ I*(u-t)) ∧
    (∀ t ∈ Icc (0:ℝ) 10, ∀ᵐ z ∂volume.restrict (Ioo (-SI.light) SI.light),
      |amperes r t z| ≤ I) ∧
    ∃ δ > (0:ℝ), ∀ b ∈ Ioc (0:ℝ) δ, ∀ z : ℝ, |z| ≤ 1 → ∀ t ∈ Icc (0:ℝ) 10,
      SI.light^2 * slabRate r z b t ≤ I

end Conduction.Sections
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
