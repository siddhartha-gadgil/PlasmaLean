/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumPrimitiveIntegral

/-! # Exact twice-integrated response on a stationary source -/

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

namespace Helium

variable {q F G H : ℝ} {r f g h : Species.Momentum → ℝ}
  {X : PhaseHilbert} {S : PhaseHilbert →L[ℝ] MaxwellGroup.State}
  {A : ℝ → PhaseHilbert →L[ℝ] MaxwellGroup.State}

theorem first_primitive (p : 0 ≤ s) (m : Measurable r) (n : ∀ y, 0 ≤ r y)
    (v : Mask g G) (w : Mask h H) (j : ∀ y, g y * r y = h y)
    (a : ∀ t ≥ (0:ℝ), A t X = read q L (fun y => h y * Real.exp (-(r y)*t)) X) :
    correction S A (fun _ => X) s =
      s • S X + (read q L g X - read q L (amplitude r g s) X) := by
  have k : IntegrableOn (fun t => read q L (amplitude r h t) X) (Ioc 0 s) :=
    ((read_cont m n w X).mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have l : IntegrableOn (fun _ => S X) (Ioc (0:ℝ) s) :=
    continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  trans ∫ t in Ioc 0 s, S X + A t X
  · unfold correction
    rw [← intervalIntegral.integral_of_le p,← intervalIntegral.integral_of_le p]
    simpa only [sub_self,sub_zero] using
      intervalIntegral.integral_comp_sub_left (a:=0) (b:=s) (fun t => S X + A t X) s

  trans ∫ t in Ioc 0 s, S X + read q L (amplitude r h t) X
  · apply setIntegral_congr_fun measurableSet_Ioc
    exact fun t e => congrArg (S X + ·) (a t e.1.le)
  rw [integral_add l k,read_integral p m n v w j X,setIntegral_const,
    Real.volume_real_Ioc,sub_zero,max_eq_left p]

/-- Two exact integrations of an attenuated constant source, with measurable,
possibly unbounded, nonnegative momentum-dependent rate. -/
theorem primitive (p : 0 < s) (m : Measurable r) (n : ∀ y, 0 ≤ r y)
    (u : Mask f F) (v : Mask g G) (w : Mask h H)
    (i : ∀ y, f y * r y = g y) (j : ∀ y, g y * r y = h y)
    (a : ∀ t ≥ (0:ℝ), A t X = read q L (fun y => h y * Real.exp (-(r y)*t)) X) :
    (s^2/2) • response S A (fun _ => X) s =
      (s^2/2) • S X + s • read q L g X - read q L f X +
        read q L (fun y => f y * Real.exp (-(r y)*s)) X := by

  have k : IntegrableOn (fun t => read q L (amplitude r g t) X) (Ioc 0 s) :=
    ((read_cont m n v X).mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have l : IntegrableOn (fun _ => read q L g X) (Ioc (0:ℝ) s) :=
    continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have z : IntegrableOn (fun t : ℝ => t • S X) (Ioc 0 s) :=
    (continuous_id'.smul continuous_const).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have l' : IntegrableOn (fun t => read q L g X - read q L (amplitude r g t) X) (Ioc 0 s) :=
    l.sub k
  have eq (t : ℝ) (e : t ∈ Ioc (0:ℝ) s) :=
    first_primitive (S:=S) e.1.le m n v w j a
  have d : (∫ t in Ioc (0:ℝ) s, t) = s^2/2 := by
    rw [← intervalIntegral.integral_of_le p.le,integral_id]
    simp
  rw [response,smul_smul,show s^2/2 * (2/s^2) = 1 by field_simp,one_smul,
    setIntegral_congr_fun measurableSet_Ioc eq,integral_add z l',
    integral_sub l k,read_integral p.le m n u v i X,integral_smul_const,d,setIntegral_const,
    Real.volume_real_Ioc,sub_zero,max_eq_left p.le]
  unfold amplitude
  abel

end Helium


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
