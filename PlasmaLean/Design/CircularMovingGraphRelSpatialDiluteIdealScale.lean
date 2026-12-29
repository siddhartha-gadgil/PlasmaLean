/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteBalance

/-! # Physical ideal quadratic form of the diluted launch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

open Bath.Burn.Rel.Mild.Pulse.Spatial Stress
namespace Dilated

namespace Physical
open Device.LaunchSI Bath.Burn Bath.Burn.Rel Bath.Burn.Rel.Mild
open GraphMetric.Dilation WallVacuum

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    {u : WallData v H pulsePermeability p q b i o U V D W Ψ C}
    {ρ σ γ : ℝ} {s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1}
    (e : Evolution u s) {L a : ℝ} (pl : 0 < L)

/-- An amplitude index for the auxiliary linear theorem. It is eliminated
from the formula for the physical energy and from the vacuum constraint. -/
def index (a : ℝ) := Gyro.epsVac / (a⁻¹)^2

theorem idx_pos (ha : 0 < a) : 0 < index a := effective_pos (inv_pos.mpr ha)

theorem field_eq (ha : 0 < a) :
    magneticUnit (index a) = Device.LaunchSI.strength a := by
  rw [index,unit_eq (inv_pos.mpr ha),Device.LaunchSI.strength,div_eq_inv_mul]

theorem mu_eq (a : ℝ) :
    permeability (index a) = permeability Gyro.epsVac / a^2 := by
  rw [index,Device.LaunchSI.permeability_eq,inv_pow,div_eq_inv_mul]

/-- The field at launch is in tesla. The pressure arguments here are
the physical pressures on the two sides of the inner sheet. -/
def quadratic (v : TraceVacuum l j A B G F) (H : Space → Space)
    (i o : CurvedFace) (Ψ : Space ≃ₜ Space) (W : Set Space)
    (L a : ℝ) (f g : Label) (X Y T : Space → Space) (γ p q : ℝ) :=
  let d := Device.LaunchSI.strength a
  (permeability Gyro.epsVac)⁻¹ * (Amplitude.magnetic v W L d X Y T +
    Load.potential (normalJump (L • Forms.torusMap v.R v.z) (movedNormal Ψ i)
      (d • (v.F ∘ Dilation.back L)) (d • (v.G ∘ Dilation.back L))) f +
    Load.potential (normalJump (L • Forms.torusMap v.S v.w) (movedNormal Ψ o)
      (d • (v.G ∘ Dilation.back L)) (d • ((H+v.correction.Y) ∘ Dilation.back L))) g) +
  scaledCompression v L X Y γ p q

/-- The physical response minimizes the physical magnetic norm under the
flux constraints from the actual exterior trace in tesla. -/
def response (v : TraceVacuum l j A B G F) (H : Space → Space)
    (W : Set Space) (L a : ℝ) (g : Label)
    (T : ShellL2 (Dilation.back L ⁻¹' (W \ core v.S v.w))) : Prop :=
  Least (Dilation.back L ⁻¹' (W \ core v.S v.w))
    (fun test => -facePair (L • Forms.torusMap v.S v.w)
      (Device.LaunchSI.strength a • ((H+v.correction.Y) ∘ Dilation.back L)) g test) T


theorem quadratic_eq (ha : 0 < a) (f g : Label) (P Q T : Space → Space) :
    Amplitude.quadratic v H i o Ψ W L (index a) f g P Q T γ p q / a^2 =
      quadratic v H i o Ψ W L a f g P Q T γ (p/a^2) (q/a^2) := by
  unfold Amplitude.quadratic quadratic
  rw [field_eq ha,mu_eq]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,scaledCompression]
  field_simp

theorem strain_eq (a r t z x y : ℝ) (ha : 0 < a) :
    strainNorm (permeability (index a)) γ p q r t z x y / a^2 =
      strainNorm (permeability Gyro.epsVac) γ (p/a^2) (q/a^2) r t z x y := by
  rw [mu_eq]
  simp only [strainNorm,div_eq_mul_inv,mul_inv_rev,inv_inv]
  field_simp

end Physical
end Dilated
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
