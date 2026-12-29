/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedHeatUniform
public import PlasmaLean.Design.CircularMovingGraphRelResolvedSetupPaid

/-! # Base units for the smooth-pulse controller and its two reference weights -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved
open Mild Rel.Transfer Mollifier Column
open Mild.Pulse Flight Rel.Kernel.Local.Reaction PhaseData
open scoped Classical
open Spatial Cuts PhotonCost Withdrawal
namespace Removal

variable {τ β c e M w Λ L F t A B C : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S₀ : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b₀ : Family J x e M 10} {U : ℝ → Space → Cell}

variable (g : Radials b₀ y L hi)
variable (d : BalancedPulse b₀ W S₀ w Λ L F hi rate)

/-- Instantaneous spatial integral with positions in metres. -/
def rateSum (U : ℝ → Space → Cell) (f : Cell → ℝ) (t : ℝ) :=
  ∫ z, f (Operation.restore U t z)

/-- Unit of 10²⁰ electrons. -/
def electrons (U : ℝ → Space → Cell) :=
  rateSum U (fun a => rawCount a 2) 0

theorem particles (U : ℝ → Space → Cell) :
    Setup.particles U 2 = 10^20 * electrons U := by
  rw [Setup.particles,integral_const_mul]
  rfl

theorem rateSum_eq (f : Cell → ℝ) (t : ℝ) :
    rateSum U f t = SI.light^3 * ∫ z, f (U t z) := by
  have h := Measure.integral_comp_inv_smul_of_nonneg volume (fun z => f (U t z)) light_pos.le
  rw [show Module.finrank ℝ Space = 3 by simp [Space],smul_eq_mul] at h
  exact h

theorem rateSum_int (tr : Trace d.profile d.evolution U)
    {f : Cell → ℝ} (m : Operation.Meter b₀.P (b₀.P.A+10*b₀.N) L A f) :
    IntegrableOn (rateSum U f) Retain.I := by
  have i := meter_integrable d tr m univ
  simp only [setIntegral_univ] at i
  exact (i.const_mul (SI.light^3)).congr (ae_of_all _ fun t => (rateSum_eq f t).symm)

theorem sharp_sum {f : Cell → ℝ} (p : 0 < Λ) (z : f 0 = 0)
    (u : f ((inventory x).cell t) = A) (w : f ((inventory y).cell t) = 0.9 * B) :
    SI.light^3 * (∫ a, f (sharpCells x y Λ t a)) =
    coreMass v (SI.light*Λ) * A + shellMass v (SI.light*Λ) * B := by
  rw [Sharp.whole x y f t p z,smul_eq_mul,smul_eq_mul,u,w]
  unfold coreMass shellMass Mollifier.inside outsideRegion
  ring

theorem compare_sum {f : Cell → ℝ} (p : 0 < Λ) (z : f 0 = 0)
    (u : f ((inventory x).cell t) = A) (w : f ((inventory y).cell t) = 0.9 * B)
    (r : ReadGap (fun z => f (U t z)) (fun z => f (sharpCells x y Λ t z)) C) :
    |rateSum U f t - (coreMass v (SI.light*Λ)*A + shellMass v (SI.light*Λ)*B)| ≤
      SI.light^3 * C := by
  rw [rateSum_eq,← sharp_sum p z u w,← mul_sub,abs_mul,abs_of_pos (pow_pos light_pos 3)]
  exact mul_le_mul_of_nonneg_left r.whole (pow_pos light_pos 3).le

theorem stock_error (tr : Trace d.profile d.evolution U) (h : Compared U x y Λ B) :
    |electrons U - (coreMass v (SI.light*Λ) + shellMass v (SI.light*Λ))| ≤ SI.light^3 * B := by
  have j : (0:ℝ) ∈ Retain.I := by norm_num [Retain.I]
  have i {n : ℝ} (a : Zone v.a c n) : rawCount ((inventory a).cell 0) 2 = n :=
    (show Measurements a ((inventory a).cell 0) 0 from (inventory a).test j).electron j
  have b := compare_sum (f:=fun a => rawCount a 2) d.length (raw_zero 2) (i x)
    (B:=1) (by rw [i y,mul_one])
    (h.stocks d.length j (readable d.profile d.evolution tr 0) 2)
  simpa only [electrons,mul_one] using b

end Removal

end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
