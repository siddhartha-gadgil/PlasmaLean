/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceInteriorReadout

/-! # Lower visitor counts on patches throughout the late pulse -/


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
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A D : Set Space} {i : Fin 4} {n : Space} {ℓ : ℝ}
open Gross.Tree.Kinetic
namespace Orbit.Magnetic.Passage

variable {B : Space → Space} {k : Collar B} {U V : Set Space} {r₀ : Patch k U}
    {t : ℝ} {ψ : ℕ → ℝ → ℝ} {κ : ℕ → ℝ} {N : ℝ}

variable {P : Measure Book} {K C E Y : ℝ} {r : Measurement d}
open Gross.Tree Gross.Transition
namespace IntervalTest
variable {Δ δ s : ℝ}
namespace Interior
variable {a₀ : Preparation}

def Adequate (r₀ : Patch k U) (v : Device τ β) (x : Zone v.a c 1)
    (ε : ℝ) (W : Set Space) (i : Fin 4) (H : ℝ) :=
    ∀ {w Λ L F M : ℝ} {A D : Set Space}
      {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
      {y : Zone v.a c 0.9} {hi : Rel.Collision.A+7000 ≤ F}
      {b : Family J x (Spatial.chargeUnit ε) M 10} {α : Fin 6 → ℝ}
      {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}
      {r : Measurement d} {C K : ℝ} {P : Measure Book},
      Measured r y K C → ObservationDomain v W w Λ A D →
      expand Λ k.Ω ⊆ shieldInner v W w Λ → Process D r.system i P →
      1 ≤ SI.light*Λ →
      Only (r₀.m.localize k.h) (tsupport r₀.η) U (SI.light*Λ) →
      ∀ s : ℝ, 1 ≤ s → ∀ Δ ∈ Ioc (0:ℝ) 1, s+Δ ≤ 10 →
      1 ≤ α i.castSucc.castSucc * Δ →
      H * (SI.light*Λ)^2 * Real.sqrt Δ / Real.sqrt (α i.castSucc.castSucc) ≤
        P.real (Rice.Wait.seen U (SI.light*Λ) Δ s)

theorem adequate (r₀ : Patch k U) (ck : Smooth k) (f : Geometry k v ε U)
    (x : Zone v.a c 1) (W : Set Space) (i : Fin 4) :
    ∃ H > (0:ℝ), Adequate r₀ v x ε W i H := by
  obtain ⟨band⟩ := bands x i r₀.regular
  obtain ⟨V,openV,m,sub,loc⟩ := r₀.neighbourhood ck band.tolerance
  obtain ⟨c₂,q₂,l₀⟩ := r₀.slices ck openV m
  let E := band.speed/2 * band.count * c₂
  have p : 0 < E := mul_pos (mul_pos (half_pos band.moving) band.positive) q₂
  obtain ⟨G,q,kG⟩ := bounded r₀ ck f x i
  refine ⟨E/(4*G),by positivity,?_⟩
  intro w Λ L F M A D S u J y hi b α d r C K P h obs o proc l g s hs Δ hΔ last rapid
  obtain ⟨ψ,κ,N,steps⟩ := stairs
  have z : Scale (α i.castSucc.castSucc) Δ := ⟨hΔ.1,hΔ.2,rapid⟩
  have m := criterion (E:=E * (SI.light*Λ)^2 * Real.sqrt Δ / Real.sqrt (α i.castSucc.castSucc)) r₀ ck h.preserved obs o proc g z q.le (window_in hs hΔ.2 last)
    (kG h obs o proc l _ z) steps (by
      filter_upwards [l₀ steps,steps.cos_bound
        (frequencyAt (SI.light*Λ) (α i.castSucc.castSucc) Δ)] with j wgt cos ig
      exact readout r₀ ck i band q₂ openV sub loc r h.preserved obs o hs last z (steps.regular j)
        (steps.slope j) cos wgt ig)
  have z' := (div_le_iff₀' (by positivity : 0 < 4*G)).mpr m
  exact le_trans (le_of_eq (by ring)) z'

end Interior
end IntervalTest
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
