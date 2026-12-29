/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFollow

/-! # Removing the thermal energy associated to the common pressure -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace LaunchTest

open Outer.Affine Outer.Slip

variable {R : ℝ → Space ≃ₜ Space} {D E W : Set Space}
    {s t r δ L M μ p q γ : ℝ} {V X B : Space → Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d : ℝ × Space}


theorem moment_int (c : Regular R) (b : IsCompact (closure D)) (t : ℝ) :
    IntegrableOn (densityAt R (fun _ => 1) t) D := by
  have e : Continuous (densityAt R (fun _ => 1) t) :=
    (density_smooth c contDiff_const).continuous.comp (continuous_const.prodMk continuous_id)
  exact (e.continuousOn.integrableOn_compact b).mono_set subset_closure

theorem reprice (c : Regular R) (a : Chart W V (R t)) (s : Side D B)
    (d : ContDiff ℝ 2 V) (h : Size V M) (p q : ℝ) :
    excess D V B 0 (fun _ => 1) p (4/3) -
      (∫ x in D, compression V (fun _ => 1) p (4/3) x) =
    excess D V B 0 (fun _ => 1) q (4/3) -
      (∫ x in D, compression V (fun _ => 1) q (4/3) x) -
      2*(p-q)*(Slip.moment D R (fun _ => 1) t - volume.real D) := by
  have m := unit_mass s (4/3)
  have l (p) := stored_int s m d h (preserved_zero D).null (fun x _ => a.pos x) p
  have i (p) := compression_int s m d a.pos p
  have b (p) := initial_int s p (4/3)
  have y : volume.real D = ∫ _ in D, (1:ℝ) := by simp
  rw [excess,excess,y,Slip.moment,← integral_sub (l p) (b p),← integral_sub (l q) (b q),
    ← integral_sub ((l p).sub' (b p)) (i p),← integral_sub ((l q).sub' (b q)) (i q),
    ← integral_sub (moment_int c s.cp t) (side_const s 1),← integral_const_mul,
    ← integral_sub (((l q).sub' (b q)).sub' (i q))
      (((moment_int c s.cp t).sub' (side_const s 1)).const_mul _)]
  apply setIntegral_congr_fun s.md
  intro x _
  simp only [stored,Nonlinear.initial,compression,heat,densityAt,Material.J,Material.F,a.jac]
  ring

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
