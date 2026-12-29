/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchBulkWeak

/-! # Bulk Piola balance yields both physical shell boundary terms -/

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

namespace Outer

namespace LaunchTest

open Outer.Affine Outer.Slip

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {Q : ℝ → Space ≃ₜ Space} {d : ℝ → Plane → ℝ} {T : ℝ → Plane → Space}


include u

theorem shell_form (a : CollarMotion (shellCollar u Ω) W Q)
    (r : PiolaBalance (OpenShell v) v.G Q μ q σ γ t)
    (z : TestOn (core v.S v.w \ core v.R v.z) X) :
    (∫ x in core v.S v.w \ core v.R v.z, piolaWork v.G Q μ q σ γ t X x) =
      movedFlux Ψ i (surfaceVector v.G Q μ q γ t X) -
      movedFlux Ψ o (surfaceVector v.G Q μ q γ t X) := by
  have s := middle_side u
  have j : Oriented Q t (core v.S v.w \ core v.R v.z) := fun x _ => a.positive t x
  obtain ⟨U,c,_,_,l⟩ := Rest.extend s.cp z
  obtain ⟨V,k,e⟩ := vector_lift s a.regular j c μ q γ
  have m := (piola_integrable a.regular j s.cp s.md (side_mem s) μ q σ γ
    (fun _ _ => c.contDiffAt)).sub (Rest.div_int s.cp k)
  have b : OpenShell v ⊆ core v.S v.w \ core v.R v.z :=
    sdiff_subset_sdiff_right subset_closure
  have w := residual_ae (v.dom.oo.sdiff isClosed_closure)
    (s.cp.of_isClosed_subset isClosed_closure (closure_mono b))
    c k (e.mono (b.trans subset_closure)) r (m.mono_set b)
  have f : (∫ x in core v.S v.w \ core v.R v.z, piolaWork v.G Q μ q σ γ t X x) =
      ∫ x in core v.S v.w \ core v.R v.z, fieldDiv V x := by
    rw [setIntegral_congr_set (shell_null u),setIntegral_congr_set
      (f:=fieldDiv V) (shell_null u)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae w,ae_restrict_mem
      (show MeasurableSet (OpenShell v) from (v.dom.oo.sdiff isClosed_closure).measurableSet)]
      with x h hx
    have d := l x (subset_closure (b hx))
    rw [← h hx,piolaWork,piolaWork,d.fderiv_eq,d.self_of_nhds]
  have p : EqOn V (surfaceVector v.G Q μ q γ t X)
      (closure (core v.S v.w \ core v.R v.z)) := by
    intro x hx
    rw [e hx,surfaceVector,surfaceVector,(l x hx).self_of_nhds]
  have d : Approximates (core v.S v.w \ core v.R v.z) V (surfaceVector v.G Q μ q γ t X)
      (∫ x in core v.S v.w \ core v.R v.z, piolaWork v.G Q μ q σ γ t X x) := by
    apply Approximates.congr _ p
    rw [f]
    exact ⟨fun _ => V,fun _ => ⟨k,Subset.rfl⟩,tendsto_const_nhds,fun _ _ _ _ => tendsto_const_nhds⟩
  rw [← u.inner,← u.outer,← image_sdiff Ψ.injective] at d ⊢
  exact d.middle u.reg u.ref.oi u.ref.oo u.axis u.ref.dom.ci u.ref.dom.co u.ref.nest

theorem shell_spatial (a : CollarMotion (shellCollar u Ω) W Q)
    (r : PiolaBalance (OpenShell v) v.G Q μ q σ γ t)
    (z : TestOn (Q t '' (core v.S v.w \ core v.R v.z)) Z) :
    (∫ x in Q t '' (core v.S v.w \ core v.R v.z), spatialWork v.G Q μ q σ γ t Z x) =
      movedFlux Ψ i (surfaceVector v.G Q μ q γ t (Z ∘ Q t)) -
      movedFlux Ψ o (surfaceVector v.G Q μ q γ t (Z ∘ Q t)) := by
  have f : TestOn (core v.S v.w \ core v.R v.z) (Z ∘ Q t) := by
    intro x hx
    have i : Q t x ∈ closure (Q t '' (core v.S v.w \ core v.R v.z)) := by
      rw [← (Q t).image_closure]
      exact mem_image_of_mem _ hx
    exact (z _ i).comp x ((a.chart t).smooth.of_le (by norm_num)).contDiffAt
  rw [← shell_form u a r f,piola_spatial (middle_side u).md a.regular
    (fun x _ => a.positive t x) _ _ _ _ _
    (fun x hx => (f x (subset_closure hx)).differentiableAt one_ne_zero),
    Function.comp_assoc,(Q t).self_comp_symm,Function.comp_id]

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
