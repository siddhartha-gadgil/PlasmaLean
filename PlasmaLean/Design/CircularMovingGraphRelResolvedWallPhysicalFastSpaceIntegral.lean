/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastSpacePrice

/-! # Integrating local momentum errors supported in a finite region -/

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

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

namespace Fast
variable {Y Z : Pulse.Exterior.Profile} {U V : ℝ → Cell}
    {f g : Species.Momentum → ℝ} {s t ρ : ℝ} {z z' : Space}
    {A : Set Space} {ψ : Weight}
open Pulse.Exterior (value dt)

variable {P : Space → Pulse.Exterior.Profile} {B : Space → ℝ → Cell}
    {R h C : ℝ} {G : Space → Space → ℝ} {I : Finset Space}

theorem section_bound {X : Species.Phase → ℝ} (a : AEStronglyMeasurable X Species.ν)
    (m : MeasurableSet A) (f : volume A ≠ ⊤) (p : 0 ≤ K)
    (e : ∀ᵐ z, eLpNorm (fun y => X (z, y)) 2 Species.μ ≤
      ENNReal.ofReal (A.indicator (fun _ => K) z)) :
    Bound X (Real.sqrt (volume.real A) * K) := by
  let F := A.indicator (fun _ => K^2)
  have j : Integrable F := (integrableOn_const f).integrable_indicator m
  have w : ∀ᵐ z, Integrable (fun y => X (z, y)^2) Species.μ ∧
      (∫ y, X (z, y)^2 ∂Species.μ) ≤ F z := by
    filter_upwards [e] with z l
    have u : MemLp (fun y => X (z, y)) 2 Species.μ :=
      (memLp_iff_eLpNorm_of_pos (by norm_num)).mpr (l.trans_lt ENNReal.ofReal_lt_top)
    refine ⟨u.integrable_sq,?_⟩
    rw [← square_integral u]
    have i := ENNReal.toReal_mono ENNReal.ofReal_ne_top l
    rw [ENNReal.toReal_ofReal (indicator_nonneg (fun _ _ => p) z)] at i
    refine (pow_le_pow_left₀ ENNReal.toReal_nonneg i 2).trans_eq ?_
    by_cases b : z ∈ A <;> simp [F,b]
  have q : AEStronglyMeasurable X Species.ν := a
  have i : Integrable (fun z => X z ^ 2) Species.ν := by
    refine (integrable_prod_iff (q.pow 2)).mpr ⟨w.mono fun _ u => u.1,?_⟩
    simp only [Pi.pow_apply,Real.norm_eq_abs,abs_pow,sq_abs]
    refine j.mono' ((q.pow 2).integral_prod_right') ?_
    filter_upwards [w] with z u
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    exact u.2
  refine Bound.of_square ((memLp_two_iff_integrable_sq q).mpr i) (by positivity) ?_
  rw [mul_pow,Real.sq_sqrt measureReal_nonneg,integral_prod _ i]
  apply (integral_mono_ae i.integral_prod_left j (w.mono fun _ u => u.2)).trans_eq
  unfold F
  rw [integral_indicator_const _ m,smul_eq_mul]

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
