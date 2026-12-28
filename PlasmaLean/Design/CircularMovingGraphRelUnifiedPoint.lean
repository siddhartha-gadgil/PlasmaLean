/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatTraceDerivative
public import PlasmaLean.Design.CircularMovingGraphRelPeaksAll

/-! # Continuous readings and genuine derivatives on the measured pulse -/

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
    {r : MeteredRun w.v w.H X Y ε par P₀ R₀ N Q L s angle w.W C Λ tol}

open Spatial

/-- Pointwise current and sharp charge at *every* central offset on one run.
The peak bound holds through the last instant. Integrals include launch,
even though a limit of the instantaneous current at launch is not needed. -/
def PointReadings (r : MeteredRun w.v w.H X Y ε par P₀ R₀ N Q L s angle w.W C Λ tol)
    (η γ : ℝ) : Prop :=
  ContinuousSections r ∧
    ∃ K ≥ (0:ℝ), K < η * |linkedSI w ε Λ| ∧
      ∀ z ∈ Ioo (-SI.light) SI.light,
        Small (instantCurrent r z) (γ * |linkedSI w ε Λ|) ∧
        (∀ t ∈ Icc (0:ℝ) 10, ∀ u ∈ Icc (0:ℝ) 10,
          (∫ s in t..u, instantCurrent r z s) = sharpFlux r t z - sharpFlux r u z) ∧
        (∀ t ∈ Ioc (0:ℝ) 10, |instantCurrent r z t| ≤ K ∧
          HasDerivWithinAt (fun u => sharpFlux r u z) (-instantCurrent r z t) (Ioc 0 10) t) ∧
        (∀ t ∈ Ioo (0:ℝ) 10, sectionCurrent r z t = instantCurrent r z t ∧
          HasDerivAt (fun u => sharpFlux r u z) (-instantCurrent r z t) t)

theorem ContinuousSections.points (h : ContinuousSections r)
    (he : 0 < ε) (p : 0 < Λ) {width η γ : ℝ} (a : AllReadings r width η γ) :
    PointReadings r η γ := by
  obtain ⟨K,k,b,law,_⟩ := a.2.1
  refine ⟨h,K,k,b,?_⟩
  intro z hz
  obtain ⟨m,sh,_⟩ := a.1.sharp z hz
  have l := (law z hz).1
  have off : ∀ᵐ s : ℝ ∂volume, s ≠ 10 := by
    rw [ae_iff]
    simp
  have eq : sectionCurrent r z =ᵐ[onPulse] instantCurrent r z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae off] with s hs v
    exact h.current_eq he p sh ⟨hs.1,lt_of_le_of_ne hs.2 v⟩
  refine ⟨small (m.integrable.congr eq) ?_,?_,
    fun _ d => ⟨h.peak he p sh l.bound d,h.derivativeWithin he p sh d⟩,
    fun _ d => ⟨h.current_eq he p sh d,h.derivative he p sh d⟩⟩
  · have e : amount (sectionCurrent r z) = amount (instantCurrent r z) :=
      integral_congr_ae (eq.mono fun _ w => congrArg norm w)
    exact e ▸ m.size
  intro t ht u hu
  rw [← l.primitive t ht u hu]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [off] with s v hs
  have j : s ∈ Ioc (0:ℝ) 10 :=
    ⟨(le_min ht.1 hu.1).trans_lt hs.1,hs.2.trans (max_le ht.2 hu.2)⟩
  exact (h.current_eq he p sh ⟨j.1,lt_of_le_of_ne j.2 v⟩).symm

end Conduction.Sections
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
