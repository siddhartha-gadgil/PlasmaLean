/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchGalerkinTrajectory

/-! # Realizing the coefficient trajectory by supported homeomorphisms -/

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

namespace Galerkin

open Quadratic

variable {ι : Type} [Fintype ι] {D : Set Space}
    {Y W : ι → Space → Space} {F : Space → Space} {x : Space} {t : ℝ}
variable {B X : Space → Space} {S : ℝ → Space ≃ₜ Space}
    {μ σ q γ : ℝ} {K Ω : Set Space}
variable {T : ℝ → Space ≃ₜ Space} {z : ℝ → ι → ℝ} {U : Set Space}


/-- All chart assertions are local in time. The equality holds
simultaneously at every spatial point, including the interface. -/
structure Acts (S T : ℝ → Space ≃ₜ Space) (Y : ι → Space → Space)
    (z : ℝ → ι → ℝ) : Prop where
  smooth : ContDiff ℝ 3 z
  launch : Two z 0 0 0
  action : ∀ᶠ t in 𝓝 (0:ℝ), ⇑(T t) = ⇑(S t) + shift Y (z t)

theorem realize (a : CollarMotion K U S) (b : Columns D Y)
    (c : ContDiff ℝ 3 z) (e : Two z 0 0 0) (l : K ⊆ Ω) (g : D ⊆ Ω) (r : Ω ⊆ U) :
    ∃ T, CollarMotion Ω U T ∧ Acts S T Y z := by
  obtain ⟨J,m,w,f⟩ := a.support
  obtain ⟨L,n,y,v⟩ := b.fixed
  let A := fun t => displacement S t + shift Y (z t)
  have j : ContDiff ℝ 3 (Function.uncurry A) :=
    (a.reg.sub contDiff_snd).add (b.regular.comp ((c.comp contDiff_fst).prodMk contDiff_snd))
  have p : A 0 = 0 := by
    ext1 x
    simp [A,e.value,shift_zero,displacement,a.initial]
  have u : J ∪ L ⊆ Ω := union_subset (w.trans l) (y.trans g)
  have i (t) : tsupport (A t) ⊆ J ∪ L :=
    (tsupport_add _ _).trans (union_subset_union (f t) (v _))
  obtain ⟨T,q,h⟩ := chart_path (m.union n) (u.trans r) u j p i
  refine ⟨T,q,c,e,?_⟩
  filter_upwards [h] with t ht
  ext1 x
  simp only [ht,A,Pi.add_apply,displacement]
  abel

theorem Columns.slice (b : Columns D Y) (a : ι → ℝ) : ContDiff ℝ 3 (shift Y a) :=
  b.regular.comp (contDiff_const.prodMk contDiff_id)

theorem Columns.off (b : Columns D Y) (a : ι → ℝ) (h : x ∉ D) :
    shift Y a =ᶠ[𝓝 x] 0 := by
  obtain ⟨K,k,l,y⟩ := b.fixed
  filter_upwards [k.isClosed.isOpen_compl.mem_nhds
    (show x ∉ K from fun g => h (l g))] with z hz
  exact image_eq_zero_of_notMem_tsupport (show z ∉ tsupport (shift Y a) from
    fun i => hz (y _ i))

namespace Acts

variable (h : Acts S T Y z)
include h

theorem off (b : Columns D Y) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∉ D, ⇑(T t) =ᶠ[𝓝 x] ⇑(S t) := by
  filter_upwards [h.action] with t i x hx
  rw [i]
  simpa using (EventuallyEq.rfl (f:=⇑(S t))).add (b.off (z t) hx)

theorem frame_eq (a : Regular S) (b : Columns D Y) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ x, Material.F T t x = frame S Y (t,z t) x := by
  filter_upwards [h.action] with t e x
  have c : ContDiff ℝ 2 (S t) := a.comp (contDiff_const.prodMk contDiff_id)
  rw [Material.F,e,fderiv_add (c.differentiable (by norm_num) _)
    ((b.slice _).differentiable (by norm_num) _)]
  rfl

theorem speed (a : Regular S) :
    ∀ᶠ t in 𝓝 (0:ℝ), Material.velocity T t =
      Material.velocity S t + shift Y (deriv z t) := by
  filter_upwards [h.action.eventually_nhds] with t j
  ext1 x
  have b : ContDiff ℝ 2 (fun s => S s x) := a.comp (contDiff_id.prodMk contDiff_const)
  have v := shift_rate (h.smooth.differentiable (by norm_num) t).hasDerivAt Y x
  exact (((b.differentiable (by norm_num) t).hasDerivAt.add v).congr_of_eventuallyEq
    (j.mono fun _ e => congrFun e x)).deriv

theorem accel (a : Regular S) :
    ∀ᶠ t in 𝓝 (0:ℝ), Material.acceleration T t =
      Material.acceleration S t + shift Y (deriv (deriv z) t) := by
  have q : ContDiff ℝ 2 (deriv z) :=
    (h.smooth.fderiv_right (by norm_num)).clm_apply (contDiff_const (c:=(1:ℝ)))
  filter_upwards [(h.speed a).eventually_nhds] with t j
  ext1 x
  have b : ContDiff ℝ 1 (fun s => Material.velocity S s x) :=
    (smooth_velocity a).comp (contDiff_id.prodMk contDiff_const)
  have v := shift_rate (q.differentiable (by norm_num) t).hasDerivAt Y x
  exact (((b.differentiable (by norm_num) t).hasDerivAt.add v).congr_of_eventuallyEq
    (j.mono fun _ e => congrFun e x)).deriv

theorem initial (a : Regular S) :
    Material.velocity T 0 = Material.velocity S 0 ∧
      Material.acceleration T 0 = Material.acceleration S 0 := by
  have i : shift Y 0 = 0 := funext (shift_zero _)
  simp only [(h.speed a).self_of_nhds,(h.accel a).self_of_nhds,
    h.launch.slope,h.launch.twice.deriv,i,add_zero,and_self]

end Acts

end Galerkin

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
