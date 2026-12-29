/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyJumpCollar

/-! # The same pressure test on both sides with no vacuum test -/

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

namespace Jump

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {φ : Space → ℝ} {k T : ℝ} {P : ℝ → Space ≃ₜ Space}

variable {m : Paths} {r : ℝ} {c : Space} {Ω : Set Space} {X V : Space → Space}


theorem paired (f : ContDiff ℝ 1 X)
    (h : EqOn (X ∘ m.gap t) 0 (core v.S v.w)ᶜ)
    (w : Momentum v W μ p q ρ σ γ m t Y) :
    (∫ x in m.inner t '' core v.R v.z, spatialWork v.F m.inner μ p ρ γ t X x) +
    (∫ x in m.shell t '' (core v.S v.w \ core v.R v.z), spatialWork v.G m.shell μ q σ γ t X x) =
      0 := by
  have j : Test v W m t X X 0 := by
    refine ⟨fun _ _ => f.contDiffAt,fun _ _ => f.contDiffAt,fun _ _ => contDiffAt_const,
      fun _ => ⟨0,by rw [map_zero,sub_self]⟩,?_,fun _ _ => rfl⟩
    intro z
    have k : X (m.gap t (Forms.torusMap v.S v.w z)) = 0 :=
      h (fun l => pathComponentIn_subset l (mem_range_self z))
    exact ⟨0,by rw [map_zero,k,Pi.zero_apply,sub_self]⟩
  have e := w X X 0 j
  have z : first 0 Y 0 = 0 := by ext; simp [first,fieldDiv,divOp]
  rw [z] at e
  simpa only [Pi.zero_apply,integral_zero,add_zero] using e

theorem shell_interior :
    ∀ᵐ x ∂volume.restrict (core v.S v.w \ core v.R v.z),
      x ∈ interior (core v.S v.w \ core v.R v.z) := by
  filter_upwards [ae_restrict_mem (v.dom.oo.measurableSet.diff v.dom.oi.measurableSet),
    ae_restrict_of_ae (core_closure_ae v.dom.inner)] with x hx hy
  refine mem_interior_iff_mem_nhds.mpr ?_
  exact mem_of_superset ((v.dom.oo.sdiff isClosed_closure).mem_nhds
    ⟨hx.1,fun l => hx.2 (hy.mp l)⟩) (sdiff_subset_sdiff_right subset_closure)

include u

theorem static_pair (f : ContDiff ℝ 1 V) (h : tsupport V ⊆ core v.S v.w) :
    (∫ x in core v.R v.z, first V v.F (μ*p) x) +
    (∫ x in core v.S v.w \ core v.R v.z, first V v.G (μ*q) x) = 0 := by
  have j := paired f (fun _ hx => image_eq_zero_of_notMem_tsupport (f := V)
    (fun k => hx (h k))) (Rest.momentum u 1 1 2 0)
  rw [show rest.shell = rest.inner from rfl,Rest.work,Rest.work] at j
  simpa only [rest,Homeomorph.refl_apply,image_id] using j

end Jump

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
