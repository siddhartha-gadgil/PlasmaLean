/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionRestExtension

/-! # Boundary integrals for independent virtual velocities on the three cells -/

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

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}


namespace Rest

variable {X B : Space → Space}

theorem stress_flux (s : Side D B) (w : TestOn D X) (P : ℝ) :
    ∃ Y, Approximates D Y (stress X B P) (∫ x in D, first X B P x) := by
  obtain ⟨Y,c,_,_,e,d⟩ := represent s w P
  refine ⟨Y,Approximates.congr ?_ e⟩
  rw [← setIntegral_congr_fun s.md d]
  exact ⟨fun _ => Y,fun _ => ⟨c,Subset.rfl⟩,tendsto_const_nhds,fun _ _ _ _ => tendsto_const_nhds⟩

include u

theorem core_work (w : TestOn (core v.R v.z) X) :
    (∫ x in core v.R v.z, first X v.F (μ*p) x) = -movedFlux Ψ i (stress X v.F (μ*p)) := by
  obtain ⟨Y,h⟩ := stress_flux (inner_side v) w (μ*p)
  rw [← u.inner] at h ⊢
  exact h.inner u.reg u.ref.oi u.axis u.ref.dom.ci

theorem shell_work (w : TestOn (core v.S v.w \ core v.R v.z) X) :
    (∫ x in core v.S v.w \ core v.R v.z, first X v.G (μ*q) x) =
      movedFlux Ψ i (stress X v.G (μ*q)) - movedFlux Ψ o (stress X v.G (μ*q)) := by
  obtain ⟨Y,h⟩ := stress_flux (middle_side u) w (μ*q)
  rw [← u.inner,← u.outer,← image_sdiff Ψ.injective] at h ⊢
  exact h.middle u.reg u.ref.oi u.ref.oo u.axis u.ref.dom.ci u.ref.dom.co u.ref.nest

/-- The wall term vanishes under the actual test condition, which
allows a virtual velocity with nonzero derivative on the wall. -/
theorem gap_work (w : TestOn (W \ core v.S v.w) X) (z : EqOn X 0 Wᶜ) :
    (∫ x in W \ core v.S v.w, first X (H+v.correction.Y) 0 x) =
      movedFlux Ψ o (stress X (H+v.correction.Y) 0) := by
  have s := outer_side u
  obtain ⟨Y,c,k,n,e,d⟩ := represent s w 0
  have h : (∫ x in W, fieldDiv Y x) = 0 :=
    zero_div u.wall.cp u.wall.op.measurableSet c k (fun x hx => n x (z hx))
  have f := u.reg.gauss o u.ref.oo (u.ref.nest (subset_closure u.axis)) u.ref.dom.co c
  rw [u.outer] at f
  rw [← setIntegral_congr_fun s.md d,setIntegral_sdiff v.dom.oo.measurableSet
    (div_int u.wall.cp c) (subset_closure.trans u.gap),h,f,zero_sub,neg_neg]
  have m (a : Plane) : movedPoint Ψ o a ∈ closure (W \ core v.S v.w) := by
    have a' : movedPoint Ψ o a ∈ frontier (core v.S v.w) := by
      rw [u.last,← Faces.last u]
      exact mem_range_self _
    rw [frontier,v.dom.oo.interior_eq] at a'
    exact subset_closure ⟨u.gap a'.1,a'.2⟩
  unfold movedFlux
  apply integral_congr_ae
  filter_upwards with a
  rw [u.reg.flux_eq,u.reg.flux_eq,e (m a)]

end Rest

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
