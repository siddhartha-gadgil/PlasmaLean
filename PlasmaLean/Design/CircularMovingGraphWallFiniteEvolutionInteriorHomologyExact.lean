/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorHomologyRates

/-! # The homologous state solves the local symmetric MHD system -/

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

variable {φ : Space → ℝ} {Ω K S : Set Space} {B : Space → Space} {μ p ρ γ : ℝ}
    {x y : Space} {k t T τ L C : ℝ} {u : ℝ → Profile MHD.Index} {χ : Space → ℝ}
    {I : Set ℝ} {Z : ℝ → ℝ → Profile MHD.Index}

theorem force_zero (h : fieldCurl B ((a k t)⁻¹ • x) = 0) (μ p γ : ℝ) :
    Interior.force (MHD.G (state k B) t) (MHD.pressure μ p γ (state k B) t) x = 0 := by
  let P := μ * p * ((a k t)⁻¹ ^ 3)^γ
  have d : MHD.pressure μ p γ (state k B) t =
      MHD.pressure P 1 γ (MHD.quiet (flux k B t)) t := by
    funext y
    simp [MHD.pressure,MHD.N,state,MHD.quiet,MHD.launch,P]
  rw [d]
  exact MHD.quiet_force (flux_curl h) _ _ _ _

theorem state_contract (e : 0 < a k t) (b : ContDiffAt ℝ 2 B ((a k t)⁻¹ • x))
    (h : fieldCurl B ((a k t)⁻¹ • x) = 0) (q : |(a k t)⁻¹ ^ 3 - 1| ≤ 1/4)
    (μ p ρ γ : ℝ) (i : MHD.Index) :
    MHD.contract μ p γ (state k B t x) (MHD.jet (state k B) t x) i =
      MHD.metric μ p ρ γ i (state k B t x) *
        MHD.jet (state k B) t x (1,radial k t x) i := by
  have c := state_regular e b
  have m : MHD.trace (MHD.jet (state k B) t x) = 3 * (k / a k t) :=
    (MHD.trace_eq c).trans (radial_div _ _ _)
  have r : |state k B t x MHD.den| ≤ 1/4 := q
  rcases i with i | i | i
  · cases i
    change MHD.contract μ p γ _ _ MHD.den = MHD.acoustic μ p γ (state k B t x) *
      MHD.jet (state k B) t x _ MHD.den
    rw [MHD.density_row,m,den_rate e b,MHD.clip_eq r,
      show MHD.number (state k B t x) = (a k t)⁻¹ ^ 3 from MHD.number_pack _ _ _]
    ring
  · change MHD.contract μ p γ _ _ (MHD.vel i) =
      _ * MHD.jet (state k B) t x _ (MHD.vel i)
    rw [← MHD.force_contract c r,force_zero h,vel_rate e b,mul_zero]
    rfl
  change MHD.contract μ p γ _ _ (MHD.mag i) = 1 * MHD.jet (state k B) t x _ (MHD.mag i)
  rw [MHD.induction_row,m,mag_rate e b,← MHD.space_read c MHD.vel]
  change fderiv ℝ (radial k t) x (flux k B t x) i - 3 * (k / a k t) * flux k B t x i = _
  rw [radial_D]
  change (k / a k t) * flux k B t x i - 3 * (k / a k t) * flux k B t x i = _
  ring

theorem state_at (gas : MHD.Gas μ p ρ γ) (m : χ x = 1)
    (e : 0 < a k t) (b : ContDiffAt ℝ 2 B ((a k t)⁻¹ • x))
    (h : fieldCurl B ((a k t)⁻¹ • x) = 0) (q : |(a k t)⁻¹ ^ 3 - 1| ≤ 1/4) :
    Cone.At (MHD.matrix μ p ρ γ χ) (Function.uncurry (state k B)) (t,x) := by
  intro i
  let d := MHD.jet (state k B) t x
  change d (1,0) i =
    ∑ j, ∑ l, MHD.matrix μ p ρ γ χ j i l x (state k B t x) * MHD.column d j l
  rw [MHD.row μ p ρ γ χ x m,state_contract e b h q μ p ρ,
    mul_div_cancel_left₀ _ (MHD.metric_pos gas i _).ne']
  change d (1,0) i = d (1,radial k t x) i - d (0,radial k t x) i
  rw [show ((1:ℝ),radial k t x) = ((1:ℝ),(0:Space)) + ((0:ℝ),radial k t x) by simp,
    map_add,Pi.add_apply,add_sub_cancel_right]

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
