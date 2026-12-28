/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridionalMeter

/-! # A two-width current estimate for every measured release in the sequence -/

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
open Conduction.Transit Conduction.Transit.Flux GraphMetric.Cuts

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



/-- Both widths and the offset may depend on the run. The comparison
constant is uniform in those choices and in the dilation. -/
theorem Growing.thin_passage (ex : Growing r α M P) (he : 0 < ε)
    (short : T ∈ Ioo (0:ℝ) 10) (pr : 0 < R) {η : ℝ} (pη : 0 < η) :
    ∃ C ≥ (0:ℝ), ∀ n (p : Space) (z h u : ℝ), 0 < u → u ≤ h → h ≤ 1 →
      (2*u)⁻¹ * passage (r n) T (patch R z u) p ≤
        2*carrierSI * ((2*h)⁻¹ * meteredAmount (r n) T (patch (R+1) z h) p) +
          C*√h + η := by
  obtain ⟨C₀,d⟩ := ex.bounds
  let Z := par.A+10*N
  let e := chargeUnit ε
  let k := ε * electricUnit ε
  have pk : 0 < k := mul_pos he (electric_pos he)
  let G := k * glancingCost R L Z e T
  let a := η/(|G|+1)
  have pa : 0 < a := by unfold a; positivity
  have small : G * a ≤ η := by
    refine (mul_le_mul_of_nonneg_right ((le_abs_self G).trans (lt_add_one _).le) pa.le).trans_eq ?_
    unfold a
    field_simp
  obtain ⟨A,gate⟩ := gate_bound pa e ex.singular_rate
  obtain ⟨K,pK,dk⟩ := Flux.cap_bound pr
  let C := k * rateCost R L Z e (par.loss+Rel.Transfer.Sensors.shift par) N T A K
    (fieldCost C₀ Z L e R)
  refine ⟨|C|,abs_nonneg _,?_⟩
  intro n p z h u pu uh hh
  have w := mul_le_mul_of_nonneg_left
    (meter_comparison (r n) short pr ex.momentum.le d₀ d pa gate pK dk p z u pu uh hh) pk.le
  rw [passage_eq (r n) he,mul_left_comm]
  refine w.trans ?_
  rw [mul_add,mul_add]
  refine add_le_add (add_le_add ?_ ?_) (by rw [← mul_assoc]; exact small)
  · rw [← mul_assoc, mul_left_comm k,show k * |chargeUnit ε| = carrierSI from si_carrier he]
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_abs_self C) (sqrt_nonneg _)
end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
