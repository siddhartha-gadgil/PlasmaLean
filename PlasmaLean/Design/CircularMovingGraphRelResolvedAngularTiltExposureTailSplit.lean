/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureTailMeasurable

/-! # Separate the affine response, the two tails and the mixed transient -/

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


namespace Exposure

variable {P H : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {slow : P →L[ℝ] H} {fast : ℝ → P →L[ℝ] H} {G : ℝ → P} {X : P}
  {a A B : ℝ}
  {f : ℝ → H} {C : ℝ}

variable (h : Damped fast G X a A B)

include h

theorem Damped.split (slow : P →L[ℝ] H) [CompleteSpace H] (u : 0 ≤ s) :
    correction slow fast G s =
      ((s • slow X + ∫ t in Ioc 0 s, slow (G t-X)) + (∫ t in Ioc 0 s, fast t X)) +
        ∫ t in Ioc 0 s, fast (s-t) (G t-X) := by
  have c := h.source.mono (show Icc 0 s ⊆ Ici 0 from fun _ k => k.1)
  have m : ∀ r ∈ Icc (0:ℝ) s, 0 ≤ s-r := fun _ a => sub_nonneg.mpr a.2
  have g := (continuous_const (y:=s)).sub (continuous_id' (X:=ℝ))
  have l := h.apply_cont m g.continuousOn (continuousOn_const (c:=X))
  have y : ContinuousOn (fun t => fast (s-t) (G t-X)) (Icc 0 s) :=
    h.apply_cont m g.continuousOn (c.sub (continuousOn_const (c:=X)))
  have e : (∫ t in Ioc 0 s, fast t X) = ∫ t in Ioc 0 s, fast (s-t) X := by
    rw [← intervalIntegral.integral_of_le u,← intervalIntegral.integral_of_le u]
    exact (by simpa only [sub_self,sub_zero] using
      (intervalIntegral.integral_comp_sub_left (a:=0) (b:=s) (fun t => fast t X) s).symm)
  have ctx {a : ℝ → H} (q : ContinuousOn a (Icc 0 s)) :
      IntegrableOn a (Ioc 0 s) := q.integrableOn_Icc.mono_set Ioc_subset_Icc_self

  have b : (∫ _ in Ioc 0 s, slow X) = s • slow X := by
    rw [setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left u]
  have z : IntegrableOn (fun t => slow (G t-X)) (Ioc 0 s) :=
    ctx (slow.continuous.comp_continuousOn (c.sub (continuousOn_const (c:=X))))
  have j : IntegrableOn (fun _ => slow X) (Ioc 0 s) := ctx continuousOn_const
  have k : IntegrableOn (fun t => slow X + slow (G t-X)) (Ioc 0 s) := j.add z
  have n : IntegrableOn (fun t => slow X + slow (G t-X) + fast (s-t) X) (Ioc 0 s) :=
    k.add (ctx l)
  rw [e,← b,← integral_add j z,← integral_add k (ctx l),← integral_add n (ctx y)]
  unfold correction
  apply integral_congr_ae
  filter_upwards with t
  simp only [map_sub]
  abel

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
