/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLoadDefect

/-! # Balance of the reference load against the complete plasma variation -/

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

namespace Affine

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d : ℝ × Space}


include u in
theorem reference (c : ContDiff ℝ 1 X) (f : EqOn X 0 Wᶜ) (γ t : ℝ) :
    (∫ x in core v.R v.z, first X v.F (μ*p) x) +
    (∫ x in core v.S v.w \ core v.R v.z, first X v.G (μ*q) x) =
      -power Ψ o v.G rest.shell t 1 (μ*q) γ X := by
  have a := Rest.motion v W univ
  have w := Rest.momentum u 1 1 γ t
  have h : EqOn (rest.shell t) (move 0) (range (Forms.torusMap v.S v.w)) := by
    intro x _
    simp [rest,move]
  have e := boundary_power u a (mem_univ t) w h c c f (fun _ _ => rfl)
  rw [Prod.fst_zero,add_zero] at e
  have k := w X X X ⟨fun _ _ => c.contDiffAt,fun _ _ => c.contDiffAt,fun _ _ => c.contDiffAt,
    fun _ => ⟨0,by rw [map_zero,sub_self]⟩,fun _ => ⟨0,by rw [map_zero,sub_self]⟩,f⟩
  rw [e,show rest.shell = rest.inner from rfl,Rest.work,Rest.work] at k
  rw [← e]
  simp only [rest,Homeomorph.refl_apply,image_id] at k e ⊢
  rw [e]
  exact eq_neg_of_add_eq_zero_left k

namespace Comparison

variable {E : Set Space} (a : Comparison E W R φ f N)
include a

theorem material (t : ℝ) : ContDiff ℝ 1 (Material.velocity R t) :=
  (smooth_velocity a.regular).comp (contDiff_const.prodMk contDiff_id)

theorem spatial (t : ℝ) : ContDiff ℝ 1 (spatialVelocity R t) :=
  (a.material t).comp ((a.charts t).backward.of_le (by norm_num))

theorem material_wall (t : ℝ) : EqOn (Material.velocity R t) 0 Wᶜ := by
  intro x hx
  have e : (fun t => R t x) = fun _ => x := funext fun s => (a.charts s).fixed hx
  rw [Material.velocity,e,deriv_const]
  rfl

theorem spatial_wall (t : ℝ) : EqOn (spatialVelocity R t) 0 Wᶜ := by
  intro x hx
  have j : (R t).symm x = x := (R t).symm_apply_eq.mpr ((a.charts t).fixed hx).symm
  rw [spatialVelocity,Function.comp_apply,j]
  exact a.material_wall _ hx

theorem work (h : IsOpen E) (s : D ⊆ E) (b : MeasurableSet D)
    (t : ℝ) (B : Space → Space) (p μ : ℝ) :
    (∫ y in R t '' D, spatialWork B R μ p 0 (4/3) t (spatialVelocity R t) y) =
      (1+(f t).1)⁻¹ ^ 2 * (∫ x in D, first (Material.velocity R t) B (μ*p) x) := by
  have j : Oriented R t D := fun x _ => by
    rw [Material.J,Material.F,(a.charts t).jac]
    exact (a.charts t).pos x
  have l := piola_spatial b a.regular j B μ p 0 (4/3)
    (fun x _ => (a.material t).differentiable one_ne_zero x)
  rw [spatialVelocity,← l,← integral_const_mul]
  apply setIntegral_congr_fun b
  intro x hx
  have k : ⇑(R t) =ᶠ[𝓝 x] fun y => (1+(f t).1) • y + (f t).2 := by
    filter_upwards [h.mem_nhds (s hx)] with y hy
    exact a.applied t (subset_closure hy)
  rw [piolaWork,mul_zero,zero_mul,add_zero,Jump.pressure (a.scale t) k]
  rw [Jump.defect,pressure_scale (a.scale t),sub_self,mul_zero,mul_zero,zero_mul,sub_zero]

end Comparison

end Affine

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
