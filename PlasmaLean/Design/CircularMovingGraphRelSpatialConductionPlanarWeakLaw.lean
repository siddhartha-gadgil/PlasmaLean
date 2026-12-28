/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarWeakSI

/-! # A signed cubic law uniform over the metered family -/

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


theorem Growing.weak_reading (ex : Growing r α M P) (pe : 0 < ε)
    (short : T ∈ Ioo (0:ℝ) 10) (bd : SheetRun.TraceBound w.v w.H w.i w.o w.Ψ D)
    (large : referenceCap (chargeUnit ε) M P D 10 par ≤ L)
    (a : MeridionalForm w) (i : Fin w.n) :
    ∃ C : ℝ, ∃ g : ℝ → ℝ,
      Reading T C (pressureUnit / w.amps i * launchImpulse w x y (chargeUnit ε) 1 0)
        (fun n => weakRatio (r n) a i) g := by
  obtain ⟨_,_,u⟩ := ex.volume_reading short bd large (charge_pos pe).ne'
    a.reference.regular.continuous a.reference.compact a.inner a.outer
  have l := u.scale (g := fun n => weakRatio (r n) a i)
    (fun n t _ => weak_ratio_eq (r n) a pe (ex.positive n) i t)
  have z := two_pi_pos.ne'
  rw [← mul_assoc,div_mul_cancel₀ _ z] at l
  exact ⟨_,_,l⟩

/-- Signed coefficient for the integrated physical conduction divided
by a winding amplitude and by the cube of the observation time. -/
def signedCoefficient (w : Device τ b) (x : Zone w.a c 1) (y : Zone w.a c 0.9)
    (ε : ℝ) (i : Fin w.n) :=
  pressureUnit / w.amps i * launchImpulse w x y (chargeUnit ε) 1 0 / 3

theorem signedCoefficient_abs (w : Device τ b) (x : Zone w.a c 1) (y : Zone w.a c 0.9)
    (pe : 0 < ε) (i : Fin w.n) :
    |signedCoefficient w x y ε i| = 2 * relativeLower w x ε i 0 := by
  have p : 0 < pressureUnit := by
    rw [← (units pe).1]
    exact mul_pos pe (sq_pos_of_pos (electric_pos pe))
  rw [signedCoefficient,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 3),
    abs_mul,abs_div,abs_of_pos p,(launch_nonzero w x y (charge_pos pe).ne' one_pos 0).1]
  unfold relativeLower
  ring

/-- Given any target precision, first take a sufficiently short fixed
interval, then a sufficiently large device and sufficiently small launch
perturbations. The bound is uniform over the subsequent choice of run. -/
theorem Prepared.weak_precision (u : Prepared w x y ε par P₀ R₀ N Q D L d₀ F hi α)
    (a : MeridionalForm w) (i : Fin w.n) {δ : ℝ} (pd : 0 < δ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ η > (0:ℝ), ∀ᶠ Λ : ℝ in atTop,
      ∀ tol, |tol| ≤ η → ∀ C,
      ∀ r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L (Sensors.radial _ d₀ F hi)
        (fun i s => α i/s^3) w.W C Λ tol,
        |averaged (weakRatio r a i) h - signedCoefficient w x y ε i| < δ := by
  refine uniform_intervals (E := fun Λ tol C =>
    MeteredRun w.v w.H x y ε par P₀ R₀ N Q L (Sensors.radial _ d₀ F hi)
      (fun i s => α i/s^3) w.W C Λ tol)
    (fun r h => |averaged (weakRatio r a i) h - signedCoefficient w x y ε i| < δ) ?_
  intro scale amp budget r large pos decay
  have ex := u.growing (r := r) large pos decay
  obtain ⟨_,g,k⟩ := ex.weak_reading u.pe (T:=1) (by constructor <;> norm_num) u.bd u.large a i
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
