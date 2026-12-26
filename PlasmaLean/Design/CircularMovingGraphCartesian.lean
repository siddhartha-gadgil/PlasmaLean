/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRebuild
public import PlasmaLean.Design.CircularMovingSpectralChart

/-! # Cartesian order eighteen traces on the physical sides -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open AmbientShift
open scoped ContDiff

open Metric


open Frequency




theorem cartesian_side (i : CurvedFace) (pos : ∀ a b, 0 < i.R a b)
    {B : Space → Space} (b : (∀ q, B (i.toTestFace.map q) = i.X (i.toTestFace.map q)) ∨
      (∀ q, B (i.toTestFace.map q) = i.Y (i.toTestFace.map q))) {l : ℝ} (pl : 0 < l) :
    ∀ᶠ x in 𝓝 (0 : ScalarModes), ∀ (Ψ : Space ≃ₜ Space) (P : Space → Space),
      movedPoint Ψ i = i.chart (synthesis 19 x) → SharpPhysical Ψ i B P →
      ∀ M : Plane → Space, M = i.chart (synthesis 19 x) →
      (∀ q, ∃ v, fderiv ℝ M q v = l • l⁻¹ • P (i.chart (synthesis 19 x) q)) →
      ∃ y : VectorModes, (fun q => (spectralTrace (s := 18) (by norm_num)).field q y) =
        fun q => l⁻¹ • P (i.chart (synthesis 19 x) q) := by
  obtain ⟨D,E,_,_,ev⟩ := chart_dual i pos
  filter_upwards [ev] with x hx Ψ P mov sharp M eq tang
  have row (e : Plane) : ∃ z : ScalarModes, ∀ q, synthesis 18 z q =
      ⟪P (i.chart (synthesis 19 x) q),fderiv ℝ (i.chart (synthesis 19 x)) q e⟫ := by
    obtain ⟨u,hu⟩ := sharp e
    obtain ⟨v,hv⟩ := tangent_spectral i e b
    refine ⟨u + v,fun q => ?_⟩
    change evaluate (s := 18) (by norm_num) q (u+v) = _
    rw [map_add]
    change synthesis 18 u q + synthesis 18 v q = _
    rw [hu,hv,correctionTrace,mov,sub_add_cancel]
  obtain ⟨a,ha⟩ := row (1,0)
  obtain ⟨d,hd⟩ := row (0,1)
  rw [eq] at tang
  have e := hx (fun q => P (i.chart (synthesis 19 x) q)) a d (fun q => by
    obtain ⟨z,hz⟩ := tang q
    exact ⟨z,hz.trans (smul_inv_smul₀ pl.ne' _)⟩) ha hd
  refine ⟨l⁻¹ • rebuild D E x a d,?_⟩
  funext q
  rw [map_smul]
  exact congrArg (l⁻¹ • ·) (e q)

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
