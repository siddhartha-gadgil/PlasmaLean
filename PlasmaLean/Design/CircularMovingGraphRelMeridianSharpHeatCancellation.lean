/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatGate

/-! # Exact cancellation of the nonintegrable second derivative -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Transit.Heat

open Pulse Rel.Average Rel.Kernel Column.Change

variable {t u v s h b R r z x y L a A K : ℝ}


open Bath

variable {ψ : Space → ℝ} {T m α : ℝ} {p X Y q : Space}

/-- The kinetic generator on a single species, including its time derivative.
Here q is the actual momentum acceleration at the observation point. -/
def generator (f : ℝ × Point → ℝ) (m α t : ℝ) (X p q : Space) :=
  fderiv ℝ f (t,X,p) (1,V m p,q) +
    α / ‖p‖^3 * AngleTest.lap (fun w => f (t,X,w)) p

theorem packet_residual (pa : 0 < a) (c : ContDiff ℝ ∞ ψ)
    (pm : 0 < m) (pα : 0 < α) (pb : 0 < b) (h : t ≤ T)
    (L z : ℝ) (X p q : Space) :
    let W := gate pa L
    let D := spread pa m α
    let v := normal m
    let u := variance D (T-t) b p
    let y := shift v (T-t) (X 1-z) p
    generator (packet ψ W D v T b z) m α t X p q =
      residual (drift ψ W D v X p (V m p) q) (T-t) u y +
        ψ X * rate pa α p * ∑ i, residual (rotations W D v i p) (T-t) u y := by
  dsimp only
  have g := gate_smooth pa L
  have d := spread_smooth pa pm α
  have pos := spread_pos pa pm pα
  rw [generator,packet_deriv c g d (normal_smooth pm) pos pb h rfl]
  change _ + _ * AngleTest.lap (fun w => ψ X *
    profile (gate pa L) (spread pa m α) (normal m) (T-t) b (X 1-z) w) p = _
  rw [lap_const,mul_left_comm (α / ‖p‖^3) (ψ X),rate_lap,
    profile_lap g d pm pos pb (sub_nonneg.mpr h)]
  rw [mul_assoc (ψ X) (gate pa L p) 3,mul_assoc (ψ X) _ (spread pa m α p),match_principal]
  ring

/-- The same divergence form applies to the actual weak test. The
compact time cutoff is constant throughout the pulse. -/
def probe (pa : 0 < a) (ψ : Space → ℝ) (L T b z m α : ℝ) (a : ℝ × Point) :=
  Spatial.clock a.1 * packet ψ (gate pa L) (spread pa m α) (normal m) T b z a

theorem clock (h : t ∈ Icc (0:ℝ) 10) :
    ∀ᶠ s in 𝓝 t, Spatial.clock s = 1 := by
  have a : t ∈ ball (0:ℝ) Spatial.clock.rIn := by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg h.1]
    exact h.2.trans_lt (by change (10:ℝ) < 11; norm_num)
  filter_upwards [isOpen_ball.mem_nhds a] with s hs
  exact Spatial.clock.one_of_mem_closedBall (ball_subset_closedBall hs)

theorem probe_generator (pa : 0 < a) (ψ : Space → ℝ)
    (ht : t ∈ Icc (0:ℝ) 10) (L T b z m α : ℝ) (X p q : Space) :
    generator (probe pa ψ L T b z m α) m α t X p q =
      generator (packet ψ (gate pa L) (spread pa m α) (normal m) T b z) m α t X p q := by
  let g := packet ψ (gate pa L) (spread pa m α) (normal m) T b z
  have e : probe pa ψ L T b z m α =ᶠ[𝓝 (t,X,p)] g := by
    filter_upwards [((continuous_fst : Continuous (@Prod.fst ℝ Point)).tendsto
      (t,X,p)).eventually (clock ht)] with w hw
    rw [probe,hw,one_mul]
  rw [generator,generator,e.fderiv_eq]
  simp only [probe,(clock ht).self_of_nhds,one_mul,g]

end Conduction.Transit.Heat
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
