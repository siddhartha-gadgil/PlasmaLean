/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteReviewVacuumOpen

/-! # Intrinsic formulation for arbitrary vacuum maps agreeing on the outer boundary -/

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

open WallPath.Nonlinear Stress Metric
open Liouville PlasmaLean.Design.ShapedWallSheet

open CurvedFace

namespace WallPath.Nonlinear.Audit
open FiniteLift WallVacuum

variable {i o : CurvedFace} {Ψ Φ χ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
    {P B V X Y Z : Space → Space} {f g : Label}

/-- There is no norm restriction on the two maps. The fixed vessel and the
Jacobian formula in Chart follow from the stated geometric assumptions. -/
theorem compact_chart {L : Set Space} (k : IsCompact L) (s : L ⊆ W) (e : EqOn Φ id Lᶜ)
    (c : ContDiff ℝ 2 Φ) (p : ∀ x, 0 < (fderiv ℝ Φ x).det) :
    Chart W (⇑Φ-id) Φ ∧ tsupport (⇑Φ-id) ⊆ W := by
  have v : ContDiff ℝ 2 (⇑Φ-id) := c.sub contDiff_id
  have a : ⇑Φ = id + (⇑Φ-id) := by abel
  have d (x) : (fderiv ℝ Φ x).det = pathJac (⇑Φ-id) 1 x := by
    conv_lhs => rw [a]
    rw [fderiv_add (differentiableAt_id (𝕜:=ℝ)) (v.differentiable (by norm_num) x),
      fderiv_id,pathJac,one_smul]
  let E := fun x => (LinearMap.equivOfDetNeZero (fderiv ℝ Φ x).toLinearMap
    (p x).ne').toContinuousLinearEquiv
  have b : ContDiff ℝ 2 Φ.symm := Φ.contDiff_symm (f₀':=E)
    (fun x => (c.differentiable (by norm_num) x).hasFDerivAt) c
  refine ⟨⟨fun x => congrFun a x,c,b,d,fun x => (d x) ▸ p x,
    fun _ hx => e (fun m => hx (s m)),fixed_vessel s e⟩,?_⟩
  refine (closure_minimal ?_ k.isClosed).trans s
  intro x hx
  by_contra n
  exact hx (sub_eq_zero.mpr (e n))

/-- Two C² diffeomorphisms with positive determinant, fixed outside compact
subsets of W, yield exactly the same vacuum affine class if they agree on Σ₂. -/
theorem vacuum_maps (u : WallData v H μ p q b i o U J D W Ψ C)
    (globalB : GlobalMagnetic (v.field H)) {L P : Set Space}
    (k : IsCompact L) (s : L ⊆ W) (e : EqOn Φ id Lᶜ)
    (c : ContDiff ℝ 2 Φ) (p₁ : ∀ x, 0 < (fderiv ℝ Φ x).det)
    (k' : IsCompact P) (s' : P ⊆ W) (e' : EqOn χ id Pᶜ)
    (c' : ContDiff ℝ 2 χ) (p₂ : ∀ x, 0 < (fderiv ℝ χ x).det)
    (eq : EqOn Φ χ (range (torusMap v.S v.w))) :
    FreeGap (W \ closure (core v.S v.w)) (H+v.correction.Y) Φ χ := by
  obtain ⟨a,b⟩ := compact_chart k s e c p₁
  obtain ⟨a',b'⟩ := compact_chart k' s' e' c' p₂
  exact vacuum_open_outer u globalB a a' b b' eq

end WallPath.Nonlinear.Audit

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
