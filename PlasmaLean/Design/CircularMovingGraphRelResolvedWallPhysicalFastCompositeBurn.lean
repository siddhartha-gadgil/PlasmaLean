/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastCompositeEnergy

/-! # All-time convergence rate of the local burn and kinetic powers -/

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

namespace Charged

theorem Energy.mono {a : Space → Cell} {U A Z : Total} {t C D : ℝ}
    {g : Cell → ℝ} (e : Energy a U A Z t η C g) (u : 0 ≤ t) (v : 0 ≤ η) (p : 0 ≤ C)
    (l : C ≤ D) : Energy a U A Z t η D g :=
  ⟨e.1.mono (mul_nonneg (le_min u v) p) (mul_le_mul_of_nonneg_left l (le_min u v)),
    fun b => (e.2 b).mono (mul_nonneg v p) (mul_le_mul_of_nonneg_left l v)⟩

/-- A single threshold and prefactor for fusion event density, fuel
kinetic energy consumed, and both daughter kinetic powers. The L² errors
on space admit the explicit correction at *all* times, with uncorrected
estimates on the interval after the initial layer. -/
theorem Controlled.power_rate (c : Controlled d L hi) (h : Chamber d L hi)
    (f : L ≤ F) (y : Isotropic d L hi Y) :
    ∃ H > (0:ℝ), ∃ C > (0:ℝ), ∀ η ∈ Ioc (0:ℝ) 1,
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H / η^2 ≤ α i) →
      ∀ {K} (r : Physical d L hi α K), ∀ t ∈ Icc 0 10, ∃ U A Z : Total,
        ⇑U =ᵐ[Species.ν] ⇑(Y t) ∧
        ⇑A =ᵐ[Species.ν] spin x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))) α t ∧
        ⇑Z =ᵐ[Species.ν] radialSeed x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))) ∧
        Energy (r.cells t) U A Z t η C (Operation.events v.a.p b.P) ∧
        Energy (r.cells t) U A Z t η C (Operation.lossK v.a.p b.P) ∧
        Energy (r.cells t) U A Z t η C (Operation.produced v.a.p b.P) ∧
        Energy (r.cells t) U A Z t η C (fun u => Rel.Q * Operation.events v.a.p b.P u +
          Operation.lossK v.a.p b.P u - Operation.produced v.a.p b.P u) := by
  obtain ⟨H,p,B,k,g⟩ := c.pairs h y
  obtain ⟨C,r,i⟩ := (pulse_read b hi f event_cont (fun {_} h => event_power h)).energy
    (hi:=hi) (d:=d) k
  obtain ⟨D,q,j⟩ := (pulse_read b hi f fuel_cont (fun {_} h => consumed h)).energy
    (hi:=hi) (d:=d) k
  obtain ⟨E,u,l⟩ := (pulse_read b hi f (energy_cont 4) (fun {_} h => produced h)).energy
    (hi:=hi) (d:=d) k
  obtain ⟨G,w,m⟩ := (pulse_read b hi f (energy_cont 5)
    (a:=fun u => Rel.Q * Operation.events v.a.p b.P u +
      Operation.lossK v.a.p b.P u - Operation.produced v.a.p b.P u)
    (fun {_} h => neutron h)).energy (hi:=hi) (d:=d) k
  refine ⟨H,p,C+D+E+G,by positivity,?_⟩
  intro η e α n a K R t o
  obtain ⟨X,U,A,Z,b₀,y₀⟩ := g η e α n a R t o
  exact ⟨U,A,Z,b₀.radial,b₀.angular,b₀.initial,
    (i o.1 e.1.le b₀ y₀).mono o.1 e.1.le r.le (by linarith),
    (j o.1 e.1.le b₀ y₀).mono o.1 e.1.le q.le (by linarith),
    (l o.1 e.1.le b₀ y₀).mono o.1 e.1.le u.le (by linarith),
    (m o.1 e.1.le b₀ y₀).mono o.1 e.1.le w.le (by linarith)⟩

end Charged

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
