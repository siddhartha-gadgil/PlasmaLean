/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditIncidentGreen

/-! # Neumann uniqueness of the incident-field correction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Metric Harmonic Axis Fields CoilControl PhaseData SmoothBoundary
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace Classical Topology

open PlasmaLean.Circular.Construction.Flow.Persist
open Stress Fields.QSRank SmoothBoundary Forms Control Newtonian
open InnerProductSpace Module
open scoped Laplacian
namespace IncidentAudit

variable {i : CurvedFace} {D N : Set Space} {I : Space → Space}
    {a : HarmonicSide (core i.R i.z)ᶜ}

/-- The boundary load is its unique continuous extension from test gradients.
Only gradients have a distinguished representative in the completed space. -/
def WeakNeumann (i : CurvedFace) (I : Space → Space) (Y : Space → Space) : Prop :=
  let D := (core i.R i.z)ᶜ
  ∃! J : gradientSpace D →L[ℝ] ℝ,
    (∀ φ : potentials, J (testMap D φ) = datum i I φ.val) ∧
    ∃ M : gradientSpace D, M.val =ᵐ[volume.restrict D] Y ∧
      (∀ χ : gradientSpace D, ⟪M,χ⟫ = J χ) ∧
      ∀ M' : gradientSpace D, (∀ χ : gradientSpace D, ⟪M',χ⟫ = J χ) → M' = M

theorem Germ.neumann (g : Germ i D N I a)
    (out : i.Outward (core i.R i.z)) (cp : IsCompact (closure (core i.R i.z))) :
    WeakNeumann i I a.Y := by
  let U := (core i.R i.z)ᶜ
  obtain ⟨M,eM⟩ := g.approx
  let J : gradientSpace U →L[ℝ] ℝ := innerSL ℝ M
  have eJ (φ : potentials) : J (testMap U φ) = datum i I φ.val := by
    change ⟪M.val, (testVector U φ).val⟫ = _
    rw [L2.inner_def]
    obtain ⟨c,k⟩ := test_regularity φ
    refine Eq.trans (integral_congr_ae ?_) (g.green out cp φ.val (c.of_le (by norm_num)) k)
    filter_upwards [eM,testVector_ae U φ] with x h₁ h₂
    rw [h₁,h₂]
  refine ⟨J,⟨eJ,M,eM,fun _ => rfl,?_⟩,?_⟩
  · intro M' h
    exact ext_inner_right ℝ fun χ => h χ
  · intro J' hj
    apply ContinuousLinearMap.ext
    exact (testMap_dense U).equalizer J'.continuous J.continuous
      (funext (fun φ => (hj.1 φ).trans (eJ φ).symm)) |> congrFun

/-- Single-face split, cubic decay and uniqueness in the completed energy
space. Neither a second torus nor a coercivity hypothesis is used. -/
theorem incident (i : CurvedFace) (out : i.Outward (core i.R i.z))
    (cp : IsCompact (closure (core i.R i.z)))
    (po : ∀ a u, 0 < i.R a u)
    (thin : ∀ x ∈ closure (core i.R i.z), infDist x mirrorAxis < 1)
    {D : Set Space} (vac : VacuumField D i.Y) (sub : range i.toTestFace.map ⊆ D)
    (zero : poloidalPeriod i.Y i.R i.z 0 = 0) :
    ∃ N I a, Germ i D N I a ∧ WeakNeumann i I a.Y := by
  obtain ⟨N,I,a,g⟩ := decompose i out cp po thin vac sub zero
  exact ⟨N,I,a,g,g.neumann out cp⟩

end IncidentAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
