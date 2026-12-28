/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorResidual

/-! # Uniform residual normal readings for the two corrected tori -/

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

variable {r : ∀ n, MeteredRun w.v w.H x y ε par P₀ R₀ N Q L
      (Sensors.radial _ d₀ F hi) angle W (budget n) (scale n) (amp n)}


def normalDifference
    (r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L s angle W C Λ tol)
    (R : ℝ) (Ψ : Space ≃ₜ Space) (j : CurvedFace) (q : AnglePoint) (t : ℝ) :=
  normalColumn r R Ψ j q t - normalColumn r R Ψ j 0 t

theorem Growing.normal_differences (ex : Growing r α M P) (short : T ∈ Ioo (0:ℝ) 10)
    (radius : 11 ≤ R) (bd : SheetRun.TraceBound w.v w.H w.i w.o w.Ψ D)
    (large : referenceCap (chargeUnit ε) M P D 10 par ≤ L) :
    ∃ K ≥ (0:ℝ), ∀ q,
      (∃ g, Reading T K 0 (fun n => normalDifference (r n) R w.Ψ w.i q) g) ∧
      (∃ g, Reading T K 0 (fun n => normalDifference (r n) R w.Ψ w.o q) g) := by
  obtain ⟨C₀,pc,f⟩ := ex.normal_limits short radius bd large
  have sing : Pulse.Sample.Singular L angle :=
    (SheetRun.cube_rates ex.power ex.law L).2.2
  obtain ⟨K,pk,k⟩ := normal_trace_ceiling w.a.p par (chargeUnit ε) M P D T pc sing short.2.le
  have law : ∀ i, ∃ l : ℝ, 0 ≤ l ∧ ∀ t, 0 < t → angle i t = l/t^3 :=
    fun i => ⟨α i,ex.power i,fun _ _ => by rw [ex.law]⟩
  have pl : 0 < R+11 := by linarith
  have cap : 22 ≤ R+11 := by linarith
  have cx := plasma_launch ex.shared.inner ex.settings.hl (chargeUnit ε)
  have cy := plasma_launch ex.shared.outer ex.settings.hl (chargeUnit ε)
  have cv := vacuum_launch (chargeUnit ε) L
  obtain ⟨u₀,v₀,i₀,o₀⟩ := f 0
  refine ⟨K,pk,?_⟩
  intro q
  obtain ⟨u,v,i,o⟩ := f q
  have a := interior_common u u₀ ex.shared ex.settings.hc ex.settings.hq cap ex.settings.hl short.2.le
  have b := vacuum_common v v₀ ex.shared ex.settings.hc ex.settings.hq cap ex.settings.hl short.2.le
  exact ⟨⟨_,i.difference i₀ a cx cy law pl short.2.le
      (k u u₀ i.cap i₀.cap a i.unchanged i₀.unchanged cx cy)
      (fun n => normalColumn_integrable (r n) (device_inner w) R T q)
      (fun n => normalColumn_integrable (r n) (device_inner w) R T 0)⟩,
    ⟨_,o.difference o₀ b cy cv law pl short.2.le
      (k v v₀ o.cap o₀.cap b o.unchanged o₀.unchanged cy cv)
      (fun n => normalColumn_integrable (r n) (device_outer w) R T q)
      (fun n => normalColumn_integrable (r n) (device_outer w) R T 0)⟩⟩

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
