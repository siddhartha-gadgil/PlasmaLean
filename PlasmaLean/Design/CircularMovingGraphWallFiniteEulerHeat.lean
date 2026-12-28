/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEulerVolume

/-! # Exact adiabatic relative energy in the moved plasma coordinates -/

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


/-- The adiabatic energy above its tangent at unit density, integrated
against physical volume. -/
def plasmaHeat (D : Set Space) (T : Space ≃ₜ Space) (p γ : ℝ) :=
  ∫ y in T '' D, heat p γ 1 (density T y)

section Cell

variable {D W : Set Space} {V B : Space → Space} {T Φ : Space ≃ₜ Space}

theorem MaterialPath.heat_integrable (a : MaterialPath D T) (w : Chart W V Φ)
    (s : Side D B) (p γ : ℝ) :
    IntegrableOn (fun y => heat p γ 1 (density (T.trans Φ) y)) (Φ '' D) := by
  have c : ContDiff ℝ 1 (T.trans Φ) := (w.smooth.of_le (by norm_num)).comp a.endpoint.1
  have j := a.moved_positive w
  have d := Euler.density_cont c j
  have e := d.rpow (continuousOn_const (c := γ)) fun y hy =>
    Or.inl (Euler.density_pos j y hy).ne'
  have k : ContinuousOn (fun y => heat p γ 1 (density (T.trans Φ) y))
      ((T.trans Φ) '' closure D) := by
    simp only [heat,one_mul,div_one]
    exact continuousOn_const.mul ((e.sub continuousOn_const).sub
      (continuousOn_const.mul (d.sub continuousOn_const)))
  rw [← a.moved]
  exact (k.integrableOn_compact
    (s.cp.image (T.trans Φ).continuous)).mono_set (image_mono subset_closure)

theorem MaterialPath.relative_heat (a : MaterialPath D T) (w : Chart W V Φ)
    (md : MeasurableSet D) (p γ : ℝ) :
    (∫ x in D, compression V (density T) p γ x) = plasmaHeat D (T.trans Φ) p γ := by
  have d (x : Space) (_ : x ∈ D) :=
    (w.smooth.differentiable (by norm_num) x).hasFDerivAt.hasFDerivWithinAt (s := D)
  rw [plasmaHeat,a.moved,integral_image_eq_integral_abs_det_fderiv_smul volume md d
    Φ.injective.injOn]
  apply setIntegral_congr_fun md
  intro x _
  change heat p γ (pathJac V 1 x) (density T x) =
    |(fderiv ℝ Φ x).det| • heat p γ 1 (density (T.trans Φ) (Φ x))
  have h := w.pos x
  rw [Euler.density_comp a.endpoint.1 (w.smooth.of_le (by norm_num)),w.jac,
    abs_of_pos h,smul_eq_mul]
  simp only [heat,div_one,one_mul]
  field_simp

theorem Chart.reference_heat (w : Chart W V Φ) (md : MeasurableSet D) (p γ : ℝ) :
    (∫ x in D, compression V (fun _ => 1) p γ x) = plasmaHeat D Φ p γ := by
  have d : density (Homeomorph.refl Space) = fun _ => 1 := by
    funext x
    simp [density,Homeomorph.refl,ContinuousLinearMap.det]
  have e := (MaterialPath.refl D).relative_heat w md p γ
  rw [d] at e
  exact e

end Cell

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {V X Y Z : Space → Space} {f g : Label}

variable {T S Φ : Space ≃ₜ Space}


namespace Trial

theorem advected_internal (a : MaterialPath (core v.R v.z) T)
    (d : MaterialPath (core v.S v.w \ core v.R v.z) S)
    (z : NullFlux (W \ core v.S v.w) Z) (γ : ℝ) (w : Motion i o Ψ W f g V Φ) :
    (advected u a d z γ).internal V μ p q =
      plasmaHeat (core v.R v.z) (T.trans Φ) (μ*p) γ +
      plasmaHeat (core v.S v.w \ core v.R v.z) (S.trans Φ) (μ*q) γ := by
  simp only [internal,advected,a.relative_heat w.map (inner_side v).md,
    d.relative_heat w.map (middle_side u).md]

theorem reference_internal (γ : ℝ) (w : Motion i o Ψ W f g V Φ) :
    (reference u γ).internal V μ p q =
      plasmaHeat (core v.R v.z) Φ (μ*p) γ +
      plasmaHeat (core v.S v.w \ core v.R v.z) Φ (μ*q) γ := by
  simp only [internal,reference,w.map.reference_heat (inner_side v).md,
    w.map.reference_heat (middle_side u).md]

end Trial

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
