/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumNegative

/-! # Interior smooth test approximation on arbitrary open sets -/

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
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


namespace Tritium
open Velocity LaunchStress
open Sensor
variable {n p E t₀ : Space} {r η D₀ : ℝ}

private theorem square_bound {μ : Measure Space} {g : Space → ℝ}
    (m : MemLp g 2 μ) (p : 0 < ε) (b : (∫ x, (g x)^2 ∂μ) ≤ ε^2) :
    eLpNorm g 2 μ ≤ ENNReal.ofReal ε := by
  rw [m.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp)]
  apply ENNReal.ofReal_le_ofReal
  norm_num [Real.norm_eq_abs,sq_abs,← one_div,← Real.sqrt_eq_rpow]
  exact Real.sqrt_le_iff.mpr ⟨p.le,b⟩

/-- The domain need have neither finite measure nor regular boundary.
First approximate in the restricted measure, then cut away the boundary. -/
theorem test_dense {U : Set Space} (u : IsOpen U) (f : Space → ℝ)
    (m : MemLp f 2 (volume.restrict U)) {ε : ℝ} (e : 0 < ε) :
    ∃ a : Space → ℝ, ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧ tsupport a ⊆ U ∧
      eLpNorm (a-f) 2 (volume.restrict U) ≤ ENNReal.ofReal ε := by
  have h := half_pos e
  obtain ⟨g,k,c,l⟩ := m.exist_eLpNorm_sub_le (by simp) (by norm_num) h
  obtain ⟨φ,b,a,r⟩ := u.exists_contDiff_support_eq (n:=⊤)
  let w := fun (n : ℕ) (x : Space) => Real.smoothTransition (n * φ x - 1)
  let A := fun (n : ℕ) => w n * g
  have s (n) : ContDiff ℝ ∞ (A n) :=
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul a).sub contDiff_const)).mul c
  have v (n) : HasCompactSupport (A n) := k.mul_left
  have q (n) : tsupport (A n) ⊆ U := by
    have t : tsupport (A n) ⊆ {x | 1 ≤ (n:ℝ) * φ x} := by
      apply closure_minimal _ (isClosed_le continuous_const (continuous_const.mul a.continuous))
      intro x j
      change 1 ≤ (n:ℝ) * φ x
      by_contra! i
      apply j
      change Real.smoothTransition (n * φ x - 1) * g x = 0
      rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr i.le),zero_mul]
    intro x i
    have y : 1 ≤ (n:ℝ) * φ x := t i
    rw [← b]
    intro z
    change φ x = 0 at z
    norm_num [z] at y
  have g₂ : MemLp g 2 (volume.restrict U) := c.continuous.memLp_of_hasCompactSupport k
  have j (n) : MemLp (A n - g) 2 (volume.restrict U) :=
    ((s n).continuous.memLp_of_hasCompactSupport (v n)).sub g₂
  have z : Tendsto (fun n => ∫ x in U, ((A n - g) x)^2) atTop (𝓝 0) := by
    rw [← integral_zero Space ℝ (μ:=volume.restrict U)]
    refine tendsto_integral_of_dominated_convergence _ (fun n =>
      (j n).integrable_sq.aestronglyMeasurable) g₂.integrable_sq ?_ ?_
    · intro n
      filter_upwards with x
      have e : 0 ≤ w n x := Real.smoothTransition.nonneg _
      have l : w n x ≤ 1 := Real.smoothTransition.le_one _
      have y : |w n x - 1| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
      rw [Real.norm_of_nonneg (sq_nonneg _),Pi.sub_apply]
      change (w n x * g x - g x)^2 ≤ _
      rw [← sub_one_mul,mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [sq_abs (w n x-1),abs_nonneg (w n x-1)])
    filter_upwards [ae_restrict_mem u.measurableSet] with x y
    rw [← b] at y
    have t : 0 < φ x := lt_of_le_of_ne (r (mem_range_self x)).1 (Ne.symm y)
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 / φ x))]
      with n i
    have p : 1 ≤ (n:ℝ) * φ x - 1 := by linarith [(div_le_iff₀ t).mp i]
    simp [A,w,Real.smoothTransition.one_of_one_le p]
  obtain ⟨n,i⟩ := (z.eventually (gt_mem_nhds (sq_pos_of_pos h))).exists
  refine ⟨A n,s n,v n,q n,?_⟩
  have d := square_bound (j n) h i.le
  rw [show A n - f = (A n - g) - (f - g) by abel]
  exact (eLpNorm_sub_le (by norm_num)).trans ((add_le_add d l).trans_eq
    (by rw [← ENNReal.ofReal_add h.le h.le,add_halves]))

end Tritium

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
