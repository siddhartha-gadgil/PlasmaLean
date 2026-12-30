/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceEulerWindow

/-! # Integration by parts with the kinetic test held fixed -/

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

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A D : Set Space} {i : Fin 4} {n : Space} {ℓ : ℝ}
open Gross.Tree.Kinetic
namespace Orbit.Magnetic.Passage

namespace Rice
open Gross Gross.Tree Gross.Transition
open CoilControl.Newton Sheet
open scoped Classical
variable {X : Gross.Angle → Space} {R Z : ℝ → ℝ → ℝ} {σ : ℝ}

variable {B : Set Space} {χ : ℕ → Space → ℝ} {Y : SI.System W}
  {U : Transition.Jet Kinetic.State}

def restriction (U : Transition.Jet Kinetic.State) (t : ℝ × Space) (x : Space) :=
  U.1 (t.1,x,t.2)

theorem restriction_smooth (m : U ∈ tests Y i) (t : ℝ × Space) :
    ContDiff ℝ 1 (restriction U t) := by
  have h := (value_smooth m).of_le (m:=1) (by simp)
  exact h.comp (by fun_prop : ContDiff ℝ 1 (fun x : Space => (t.1,x,t.2)))

def gradientRead (U : Transition.Jet Kinetic.State) (i : Fin 4) (z : Slice) :=
  fderiv ℝ (restriction U z.1) z.2 (SI.speed i z.1.2)

theorem gradientRead_cont (m : U ∈ tests Y i) : Continuous (gradientRead U i) := by
  have h : ContDiff ℝ ∞ (Function.uncurry (fun (z : Slice) (x : Space) =>
      restriction U z.1 x)) :=
    (value_smooth m).comp (by fun_prop :
      ContDiff ℝ ∞ (fun w : Slice × Space => (w.1.1.1,w.2,w.1.1.2)))
  exact (h.fderiv (contDiff_snd (n:=0)) (by simp)).continuous.clm_apply
    ((SI.speed_smooth i).continuous.comp (continuous_snd.comp continuous_fst))

theorem flow_cont (m : U ∈ tests Y i) {g : Space → ℝ} (c : ContDiff ℝ ∞ g) :
    Continuous (flow i g U) :=
  (value_smooth m).continuous.mul (((c.continuous_fderiv (by simp)).comp
    (continuous_fst.comp continuous_snd)).clm_apply
      ((SI.speed_smooth i).continuous.comp (continuous_snd.comp continuous_snd)))

theorem Window.parts (l : Window A B χ) (m : U ∈ tests Y i) (n : ℕ) (t : ℝ × Space) :
    (∫ x in B, flow i (χ n) U (point (t,x))) =
      -(∫ x in B, gradientRead U i (t,x) * χ n x) := by
  let f := restriction U t
  let v := SI.speed i t.2
  have a : ContDiff ℝ 1 f := restriction_smooth m t
  have b := l.smooth n
  have h (x : Space) (u : x ∉ B) : f x * fderiv ℝ (χ n) x v = 0 := by
    simp [(l.vanishes n x u).2]
  have k (x : Space) (u : x ∉ B) : fderiv ℝ f x v * χ n x = 0 := by
    simp [(l.vanishes n x u).1]
  have w {g : Space → ℝ} (c : Continuous g) (z : ∀ x ∉ B, g x = 0) :
      Integrable g volume :=
    (c.continuousOn.integrableOn_compact l.compact).integrable_of_forall_notMem_eq_zero z
  change (∫ x in B, f x * fderiv ℝ (χ n) x v) = -(∫ x in B, fderiv ℝ f x v * χ n x)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h,
    setIntegral_eq_integral_of_forall_compl_eq_zero k]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (w (((a.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul b.continuous) k)
    (w (a.continuous.mul ((b.continuous_fderiv (by simp)).clm_apply continuous_const)) h)
    (w (a.continuous.mul b.continuous) (fun x u => by simp [(l.vanishes n x u).1]))
    (fun x _ => a.differentiable one_ne_zero x) (fun x _ => b.differentiable (by simp) x)

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
