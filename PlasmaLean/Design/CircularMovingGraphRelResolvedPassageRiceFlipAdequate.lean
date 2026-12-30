/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceFlipCriterion

/-! # Directional budget lower bound on a single matched patch -/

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

namespace Rice
open Gross Gross.Tree Gross.Transition
open CoilControl.Newton Sheet
open scoped Classical
variable {X : Gross.Angle → Space} {R Z : ℝ → ℝ → ℝ} {σ : ℝ}

namespace Encounter
variable {Y : SI.System W} {P : Measure Kinetic.Book} {z : Kinetic.Book}
    {t Δ : ℝ}


open Resolved.Maximal
variable {r : Measurement d} {A₀ D₀ U : Set Space} {G : ℝ → Phase → ℝ}
  {a₀ b₀ : I} {s δ η C : ℝ} {χ h : Space → ℝ} {u₀ : Jet Phase}

open IntervalTest
variable {B : Space → Space} {k : Collar B} {r₀ : Patch k U}
  {ψ : ℕ → ℝ → ℝ} {κ : ℕ → ℝ} {N E H K : ℝ}

def AdequateSign (r₀ : Patch k U) (v : Device τ β) (x : Zone v.a c 1)
    (ε : ℝ) (W : Set Space) (i : Fin 4) (H : ℝ) :=
    ∀ {w Λ L F M : ℝ} {A₀ A D : Set Space}
      {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
      {y : Zone v.a c 0.9} {hi : Rel.Collision.A+7000 ≤ F}
      {b : Family J x (Spatial.chargeUnit ε) M 10} {α : Fin 6 → ℝ}
      {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}
      {r : Measurement d} {C K : ℝ} {P : Measure Kinetic.Book},
      Measured r y K C → ObservationDomain v W w Λ A₀ D →
      expand Λ k.Ω ⊆ shieldInner v W w Λ → Process D r.system i P →
      1 ≤ SI.light*Λ →
      Only (r₀.m.localize k.h) (tsupport r₀.η) U (SI.light*Λ) →
      Aligned (r₀.m.localize k.h) (tsupport r₀.η) A (SI.light*Λ) →
      Edge A U (SI.light*Λ) → Cuts.Regular A → IsOpen A → Bornology.IsBounded A →
      closure A ⊆ protectedSI v W w Λ → ClockData P A i →
      ∀ σ : ℝ, |σ| = 1 → ∀ Δ ∈ Ioc (0:ℝ) 1, 1 ≤ α i.castSucc.castSucc * Δ →
        H * (SI.light*Λ)^2 * Real.sqrt Δ / Real.sqrt (α i.castSucc.castSucc) ≤
          dirTotal P A σ Δ

theorem adequate_sign (r₀ : Patch k U) (ck : Smooth k) (f : Geometry k v ε U)
    (x : Zone v.a c 1) (W : Set Space) (i : Fin 4) :
    ∃ H > (0:ℝ), AdequateSign r₀ v x ε W i H := by
  obtain ⟨band⟩ := Interior.bands x i r₀.regular
  obtain ⟨V,openV,m,sub,loc⟩ := r₀.neighbourhood ck band.tolerance
  obtain ⟨c₂,q₂,l₀⟩ := r₀.slices ck openV m
  let E := band.speed/2 * band.count * c₂
  have p : 0 < E := mul_pos (mul_pos (half_pos band.moving) band.positive) q₂
  obtain ⟨G,q,kG⟩ := IntervalTest.bounded r₀ ck f x i
  refine ⟨E/(2*G)/6,by positivity,?_⟩
  intro w Λ L F M A₀ A D S u J y hi b α d r C K P h obs o proc l g e edge reg op bd far
    clock σ sign Δ hΔ rapid
  have := proc.finite
  have z : Scale (α i.castSucc.castSucc) Δ := ⟨hΔ.1,hΔ.2,rapid⟩
  have goal := directional_payment clock op sign hΔ
    ((E * (SI.light*Λ)^2 * Real.sqrt Δ / Real.sqrt (α i.castSucc.castSucc)) / (2*G))
  refine le_trans (le_of_eq ?_) (goal ?_)
  · ring
  intro a ha
  let s := a + Δ
  have hs : 1 ≤ s := by unfold s; linarith [ha.1,hΔ.1]
  have last : s+Δ ≤ 10 := by unfold s; linarith [ha.2,hΔ.2]
  obtain ⟨ψ,κ,N,steps⟩ := stairs
  have v := signed_criterion (E:=E * (SI.light*Λ)^2 * Real.sqrt Δ / Real.sqrt
    (α i.castSucc.castSucc)) r₀ ck h.preserved obs o proc g e edge reg op bd far sign
    z q.le (Interior.window_in hs hΔ.2 last) (kG h obs o proc l _ z) steps (by
      filter_upwards [l₀ steps,steps.cos_bound
        (frequencyAt (SI.light*Λ) (α i.castSucc.castSucc) Δ)] with j wgt cos ig
      exact Interior.readout r₀ ck i band q₂ openV sub loc r h.preserved obs o hs last z
        (steps.regular j) (steps.slope j) cos wgt ig)
  rw [show s-Δ = a by unfold s; ring,show s+Δ = a+2*Δ by unfold s; ring] at v
  exact (div_le_iff₀' (by positivity : 0 < 2*G)).mpr v

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
