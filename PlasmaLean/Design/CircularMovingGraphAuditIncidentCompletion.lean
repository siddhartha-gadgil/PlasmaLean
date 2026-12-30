/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditIncidentTrace

/-! # Identification with the homogeneous exterior energy completion -/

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

theorem smooth_isometry (i : CurvedFace) (g : SmoothPotential) :
    ‖smoothMap (core i.R i.z)ᶜ g‖^2 =
      ∫ x in (closure (core i.R i.z))ᶜ, ‖_root_.gradient g.val.val x‖^2 := by
  rw [smoothMap,testMap_sq,open_exterior i]

/-- With the isometry and density above, this identifies the same weak
equation when one uses smooth compact tests on the closed exterior and
measures the gradient on the open exterior. -/
theorem Germ.completion (g : Germ i D N I a)
    (out : i.Outward (core i.R i.z)) (cp : IsCompact (closure (core i.R i.z))) :
    let E := (core i.R i.z)ᶜ
    let Ω := (closure (core i.R i.z))ᶜ
    ∃! J : gradientSpace E →L[ℝ] ℝ,
      (∀ f, J (smoothMap E f) = datum i I f.val.val) ∧
      (∀ φ : Space → ℝ, SmoothTrace E φ →
        ∃ v : gradientSpace E, v.val =ᵐ[volume.restrict Ω] _root_.gradient φ ∧
          J v = datum i I φ) ∧
      ∃ M : gradientSpace E, M.val =ᵐ[volume.restrict Ω] a.Y ∧
        (∀ χ : gradientSpace E, ⟪M,χ⟫ = J χ) ∧
        ∀ M' : gradientSpace E, (∀ χ : gradientSpace E, ⟪M',χ⟫ = J χ) → M' = M := by
  intro E Ω
  obtain ⟨J,⟨jd,rep⟩,_⟩ := g.neumann out cp
  have own (f : SmoothPotential) : J (smoothMap E f) = datum i I f.val.val := jd f.val
  refine ⟨J,⟨own,?_,?_⟩,?_⟩
  · intro φ h
    have op : IsOpen (core i.R i.z) :=
      i.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
    obtain ⟨f,e⟩ := h.realize op.isClosed_compl
    refine ⟨smoothMap E f,?_,(own f).trans ?_⟩
    · refine EventuallyEq.trans ?_ (g := _root_.gradient f.val.val) ?_
      · unfold Ω
        rw [open_exterior i]
        exact testVector_ae E f.val
      · have o : IsOpen Ω := isClosed_closure.isOpen_compl
        filter_upwards [ae_restrict_mem o.measurableSet] with x hx
        have eq : f.val.val =ᶠ[𝓝 x] φ :=
          (e.mono (compl_subset_compl.mpr subset_closure)).eventuallyEq_of_mem (o.mem_nhds hx)
        rw [_root_.gradient,_root_.gradient,eq.fderiv_eq]
    · rw [datum,datum]
      congr 2
      funext q
      exact congrArg (· * SmoothBoundary.flux i I q) (e (fun h => pathComponentIn_subset h (mem_range_self q)))
  · unfold Ω
    rw [open_exterior i]
    exact rep
  · intro J' h
    apply ContinuousLinearMap.ext
    exact congrFun ((smooth_dense E).equalizer J'.continuous J.continuous
      (funext fun f => (h.1 f).trans (own f).symm))

end IncidentAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
