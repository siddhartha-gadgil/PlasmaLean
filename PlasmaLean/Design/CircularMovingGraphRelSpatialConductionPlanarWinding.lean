/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarMeterSI

/-! # A lower bound relative to the realized winding current -/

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

theorem Reading.scale {f g : ℕ → ℝ → ℝ} {u : ℝ → ℝ} {A B : ℝ}
    (a : Reading T C B f u) (eq : ∀ n, ∀ t ∈ Ioc 0 T, g n t = A * f n t) :
    Reading T (|A| * C) (A*B) g (fun t => A*u t) := by
  have h (n) : g n =ᵐ[volume.restrict (Ioc 0 T)] fun t => A * f n t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact eq n t ht
  refine ⟨fun n => ((a.integrable n).const_mul A).congr (h n).symm,
    continuousOn_const.mul a.continuous,?_,?_,?_⟩
  · intro t ht
    rw [abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (a.bound t ht) (abs_nonneg _)
  · have k := a.limit.const_mul |A|
    rw [mul_zero] at k
    apply k.congr'
    filter_upwards with n
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [h n] with t e
    rw [e,← mul_sub,abs_mul]
  · simp only [mul_div_assoc]
    exact a.coefficient.const_mul A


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

/-- SI response divided by a fixed nonzero physical winding current.
The quotient is dimensionless. It is evaluated over a paired neighborhood
of the launched interfaces. It does not measure all transported charge
through a meridional half-plane. -/
def relativeProbe (r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L s angle W C Λ tol)
    (i : Fin w.n) (φ t : ℝ) := meridianProbeSI r φ t / w.windingAmp ε Λ i

theorem Growing.relative_reading (ex : Growing r α M P) (pe : 0 < ε)
    (short : T ∈ Ioo (0:ℝ) 10) (bd : SheetRun.TraceBound w.v w.H w.i w.o w.Ψ D)
    (large : referenceCap (chargeUnit ε) M P D 10 par ≤ L) (i : Fin w.n) (φ : ℝ) :
    ∃ C : ℝ, ∃ g : ℝ → ℝ,
      Reading T C (pressureUnit / w.amps i * launchImpulse w x y (chargeUnit ε) 1 φ)
        (fun n => relativeProbe (r n) i φ) g := by
  obtain ⟨_,_,a⟩ := ex.meridian short bd large φ
  exact ⟨_,_,a.scale (fun n _ ht => winding_ratio (r n) pe (ex.positive n) i φ ht.2)⟩

/-- No decay in the ratio can follow from dilation alone for this
observable. For every fixed sufficiently short time interval, the signed
time primitive is bounded away from zero relative to each winding with
nonzero amplitude. The leading coefficient is given by the shell period
and the core inventory. -/
theorem Growing.relative_nonzero (ex : Growing r α M P) (pe : 0 < ε)
    (bd : SheetRun.TraceBound w.v w.H w.i w.o w.Ψ D)
    (large : referenceCap (chargeUnit ε) M P D 10 par ≤ L)
    (i : Fin w.n) (pi : w.amps i ≠ 0) (φ : ℝ) :
    let B := pressureUnit / |w.amps i| * total x (chargeUnit ε) *
      |Stress.meridional (Forms.torusMap w.v.R w.v.z) w.v.G φ|
    0 < B ∧
    (∃ J : ℝ → ℝ,
      (∀ h ≤ 1, Tendsto (fun n => averaged (relativeProbe (r n) i φ) h) atTop (𝓝 (J h))) ∧
      Tendsto J (𝓝[>] 0) (𝓝 (pressureUnit / w.amps i * launchImpulse w x y (chargeUnit ε) 1 φ/3))) ∧
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop,
      B/24 * h^3 < |∫ t in Ioc 0 h, relativeProbe (r n) i φ t| := by
  intro B
  obtain ⟨_,_,a⟩ := ex.relative_reading pe (T := 1) (by constructor <;> norm_num) bd large i φ
  obtain ⟨k,z⟩ := launch_nonzero w x y (charge_pos pe).ne' zero_lt_one φ
  have p : 0 < pressureUnit := by
    rw [← (units pe).1]
    exact mul_pos pe (sq_pos_of_pos (electric_pos pe))
  have neq := mul_ne_zero (div_ne_zero p.ne' pi) z
  have q : |pressureUnit / w.amps i * launchImpulse w x y (chargeUnit ε) 1 φ| = B/4 := by
    rw [abs_mul,abs_div,abs_of_pos p,k]
    unfold B
    ring
  have b := a.nonzero zero_lt_one neq
  rw [q,show B/4/6 = B/24 by ring] at b
  exact ⟨by linarith [abs_pos.mpr neq],⟨_,a.primitive zero_lt_one⟩,b⟩

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
