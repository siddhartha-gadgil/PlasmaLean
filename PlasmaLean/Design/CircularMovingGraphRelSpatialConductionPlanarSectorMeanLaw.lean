/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorUnits

/-! # Uniform short-interval precision for the exact angular mean -/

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
      (Sensors.radial _ d₀ F hi) angle w.W (budget n) (scale n) (amp n)}


variable {ρ : ℝ}

theorem Growing.relative_mean (ex : Growing r α M P) (pe : 0 < ε)
    (short : T ∈ Ioo (0:ℝ) 10) (bd : SheetRun.TraceBound w.v w.H w.i w.o w.Ψ D)
    (large : referenceCap (chargeUnit ε) M P D 10 par ≤ L)
    (m : BodyMask w) (i : Fin w.n) :
    ∃ C : ℝ, ∃ g : ℝ → ℝ,
      Reading T C (pressureUnit / w.amps i * launchImpulse w x y (chargeUnit ε) 1 0)
        (fun n => detectorRatio (r n) (m.meanField) i) g := by
  obtain ⟨_,_,u⟩ := ex.raw_reading short bd large (charge_pos pe).ne' m
  have h : ∀ n t, detectorRatio (r n) m.meanField i t = (pressureUnit / w.amps i / (2*π)) *
      volumeTest (scale n) (density (r n) t) m.angularField := by
    intro n t
    rw [detector_eq _ _ pe (ex.positive n),BodyMask.meanField,volumeTest,volumeTest]
    simp_rw [Pi.smul_apply,real_inner_smul_right,integral_const_mul]
    ring
  have l := u.scale (g := fun n => detectorRatio (r n) m.meanField i) (fun n t _ => h n t)
  rw [←mul_assoc,div_mul_cancel₀ _ two_pi_pos.ne'] at l
  exact ⟨_,_,l⟩

/-- Given any target precision, first take a sufficiently short fixed
interval, then a sufficiently large device and sufficiently small launch
perturbations. The bound is uniform over the subsequent choice of run. -/
theorem Prepared.mean_precision (u : Prepared w x y ε par P₀ R₀ N Q D L d₀ F hi α)
    (m : BodyMask w) (i : Fin w.n) {δ : ℝ} (pd : 0 < δ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ η > (0:ℝ), ∀ᶠ Λ : ℝ in atTop,
      ∀ tol, |tol| ≤ η → ∀ C,
      ∀ r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L (Sensors.radial _ d₀ F hi)
        (fun i s => α i/s^3) w.W C Λ tol,
        |averaged (detectorRatio r (m.meanField) i) h - signedCoefficient w x y ε i| < δ := by
  refine uniform_intervals (E := fun Λ tol C =>
    MeteredRun w.v w.H x y ε par P₀ R₀ N Q L (Sensors.radial _ d₀ F hi)
      (fun i s => α i/s^3) w.W C Λ tol)
    (fun r h => |averaged (detectorRatio r (m.meanField) i) h - signedCoefficient w x y ε i| < δ) ?_
  intro scale amp budget r large pos decay
  have ex := u.growing (r := r) large pos decay
  obtain ⟨_,g,k⟩ := ex.relative_mean u.pe (T:=1) (by constructor <;> norm_num) u.bd u.large m i
  obtain ⟨p,q⟩ := k.primitive zero_lt_one
  filter_upwards [Metric.tendsto_nhds.mp q (δ/2) (half_pos pd),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with h l ht
  filter_upwards [Metric.tendsto_nhds.mp (p h (show h < 1 from ht).le) (δ/2) (half_pos pd)]
    with n hn
  rw [← Real.dist_eq]
  exact (dist_triangle _ (averaged g h) _).trans_lt
    ((add_lt_add hn l).trans_eq (add_halves δ))

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
