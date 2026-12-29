/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchLocal

/-! # Two-sided energy estimates for the nonextendible launches -/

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
variable {d : ℝ × Space}


include u in
theorem active_point (g : IsOpen Ω) (h : frontier (core v.S v.w) ⊆ Ω)
    (nd : d ≠ 0) : ∃ x ∈ (Ω ∩ (closure (core v.R v.z))ᶜ) ∩ core v.S v.w,
      Outer.Affine.change d x ≠ 0 := by
  by_contra! j
  have e : EqOn (Outer.Affine.change d) 0 ((Ω ∩ (closure (core v.R v.z))ᶜ) ∩ core v.S v.w) :=
    fun x hx => j x hx
  apply nd
  apply Outer.Affine.zero_of_tangent v.dom.outer
  intro y
  refine ⟨0,?_⟩
  rw [map_zero]
  have f := (Faces.last u).subset (mem_range_self y)
  exact (e.closure (Outer.Affine.smooth d).continuous continuous_const
    ((g.inter isClosed_closure.isOpen_compl).inter_closure
      ⟨⟨h f,fun k => f.2 (v.dom.oo.interior_eq.symm ▸ v.nested k)⟩,
        frontier_subset_closure f⟩)).symm

include u in
theorem active_energy (a : Regular R) (g : IsOpen Ω) (h : frontier (core v.S v.w) ⊆ Ω)
    (e : EqOn (Material.velocity R 0) (Outer.Affine.change d) Ω)
    (nd : d ≠ 0) (pm : 0 < μ) (pr : 0 < ρ) (ps : 0 < σ) :
    0 < motionEnergy v μ ρ σ (Drift.paths R) 0 := by
  obtain ⟨x,hx,b⟩ := active_point u g h nd
  let L := (Ω ∩ (closure (core v.R v.z))ᶜ) ∩ core v.S v.w
  have sub : L ⊆ core v.S v.w \ core v.R v.z :=
    fun _ y => ⟨y.2,fun j => y.1.2 (subset_closure j)⟩
  have op : IsOpen L := (g.inter isClosed_closure.isOpen_compl).inter v.dom.oo
  have cp : IsCompact (closure L) :=
    v.dom.co.of_isClosed_subset isClosed_closure (closure_mono inter_subset_right)
  have l : Material.velocity R 0 x ≠ 0 := by rwa [e hx.1.1]
  have c : Continuous (Material.velocity R 0) :=
    (smooth_velocity a).continuous.comp (continuous_const.prodMk continuous_id)
  have i : IntegrableOn (fun x => μ*σ*‖Material.velocity R 0 x‖^2)
      (core v.S v.w \ core v.R v.z) :=
    (continuous_const.mul (c.norm.pow 2)).continuousOn.integrableOn_compact
      v.dom.co |>.mono_set (sdiff_subset.trans subset_closure)
  refine add_pos_of_nonneg_of_pos
    (integral_nonneg fun _ => mul_nonneg (mul_pos pm pr).le (sq_nonneg _))
    ((kinetic_pos a cp op pm ps hx l).trans_le ?_)
  exact setIntegral_mono_set i (Eventually.of_forall fun _ =>
    mul_nonneg (mul_pos pm ps).le (sq_nonneg _)) (Eventually.of_forall fun _ => @sub _)

theorem kinetic_upper (a : Regular R) (s : Size (Material.velocity R 0) N)
    (k : IsCompact (closure D)) (md : MeasurableSet D) (pm : 0 ≤ μ) (pr : 0 ≤ ρ) :
    kinetic D R μ ρ 0 ≤ volume.real D * (μ*ρ*N^2) := by
  have c : Continuous (Material.velocity R 0) :=
    (smooth_velocity a).continuous.comp (continuous_const.prodMk continuous_id)
  have i : IntegrableOn (fun x => μ*ρ*‖Material.velocity R 0 x‖^2) D :=
    (continuous_const.mul (c.norm.pow 2)).continuousOn.integrableOn_compact k
      |>.mono_set subset_closure
  rw [← smul_eq_mul,← setIntegral_const]
  refine setIntegral_mono_on i (integrableOn_const (lt_of_le_of_lt (measure_mono subset_closure)
    k.measure_lt_top).ne) md ?_
  exact fun x _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (s x).1 _) (mul_nonneg pm pr)

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
