/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumElliptic

/-! # A signed mixed tritium moment close to the outward normal -/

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

variable {q : ℝ} (g : Species.Seed (charges q))

def mixed (E n : Space) (p : Space) := g.val (1,p)*Velocity.pair q E n 1 p

theorem mixed_int (E n : Space) : Integrable (mixed g E n) :=
  Measure.ae_count_iff.mp (test_integrable g (pair_cont _ E n)).prod_right_ae 1

theorem mixed_sq (n : Space) :
    (∫ p, mixed g n n p) = q*vv (masses 1) n (fun p => g.val (1,p)) := by
  rw [vv,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  rw [mixed,Velocity.pair,show charges q 1 = q from rfl]
  ring

theorem mixed_cross (E n u : Space) (h : 0 < q) {r : ℝ} (k : 0 < r)
    (j : E = r • (n + (1/4:ℝ) • u)) :
    r * (7*(∫ p, mixed g n n p) - ∫ p, mixed g u u p) ≤
      8*(∫ p, mixed g E n p) := by
  rw [← integral_const_mul,← integral_sub ((mixed_int g n n).const_mul (7:ℝ)) (mixed_int g u u),
    ← integral_const_mul,← integral_const_mul]
  apply integral_mono (((((mixed_int g n n).const_mul (7:ℝ)).sub (mixed_int g u u))).const_mul r)
    ((mixed_int g E n).const_mul _)
  intro p
  simp only [Pi.sub_apply,mixed,Velocity.pair,j,real_inner_smul_left,inner_add_left,
    show charges q 1 = q from rfl]
  have w := mul_nonneg (mul_nonneg (mul_nonneg k.le (g.nonneg (1,p))) h.le)
    (sq_nonneg (⟪n,Average.V (masses 1) p⟫ + ⟪u,Average.V (masses 1) p⟫))
  linarith only [w]

theorem mixed_pos (E n u : Space) (h : 0 < q) {r : ℝ} (k : 0 < r)
    (j : E = r • (n + (1/4:ℝ) • u)) {B : ℝ} (p : 0 < B)
    (a : B ≤ vv (masses 1) n (fun p => g.val (1,p)))
    (b : vv (masses 1) u (fun p => g.val (1,p)) ≤ 3*B) :
    0 < ∫ p, mixed g E n p := by
  have s := mixed_cross g E n u h k j
  rw [mixed_sq,mixed_sq] at s
  have m : 0 < 7*vv (masses 1) n (fun p => g.val (1,p)) -
      vv (masses 1) u (fun p => g.val (1,p)) := by linarith
  linarith only [s,mul_pos k (mul_pos h m)]

theorem mixed_row {f : Species.Phase → ℝ} (z E n : Space)
    (h : (fun p => f (z,p)) = g.val) :
    ⟪fluxRow q f E z,n⟫ = ∫ p, mixed g E n p := by
  have k : Integrable (fun p => g.val p • tag q E p) Species.μ :=
    (g.cont.smul (tag_c _ _)).integrable_of_hasCompactSupport g.compact.smul_right
  rw [fluxRow,Velocity.moment]
  simp_rw [show ∀ p, f (z,p) = g.val p from congrFun h]
  rw [integral_prod _ k,integral_count,Finset.sum_eq_single_of_mem (1:Fin 6) (Finset.mem_univ 1)]
  · rw [real_inner_comm,← integral_inner (Measure.ae_count_iff.mp k.prod_right_ae 1)]
    apply integral_congr_ae
    filter_upwards with p
    simp only [tag,unitRate,ite_true,one_smul,streamRow,mobility,mixed,Velocity.pair,
      real_inner_smul_right,mul_assoc]
  intro j _ v
  simp [tag,unitRate,v]

end Tritium

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
