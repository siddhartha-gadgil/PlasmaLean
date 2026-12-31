/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedVirialVariance

/-! # Equality in magnetic smoothing forces a locally constant field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground InnerProductSpace
open scoped Classical
open Mollifier Mollifier.Residual LaunchStress

namespace Virial

variable {τ β : ℝ} {v : Device τ β} {r M : ℝ}
variable {u : Traces v} {J : Gaps u} {S : Space → Space →ₗ[ℝ] Space}

open MaxwellGroup MaxwellGroup.Kernel MaxwellGroup.Kirchhoff

theorem magnetic_inj : Function.Injective MaxwellGroup.magnetic := by
  intro x y h
  have g := (map_sub MaxwellGroup.magnetic x y).trans (sub_eq_zero.mpr h)
  have b := pair_mag (x-y) (x-y)
  rw [g,inner_zero_left,real_inner_self_eq_norm_sq] at b
  exact sub_eq_zero.mp (norm_eq_zero.mp (by simpa using b.symm))

/-- A smooth Maxwell average attaining the full energy has all its
small translates identical. This conclusion is pointwise. -/
theorem rigid (v : Device τ β) (p : 0 < r)
    (h : (∫ y, ‖smoothField r (selfField v) y‖^2) = ∫ y, ‖selfField v y‖^2)
    (x : Space) :
    smoothField r (selfField v) =ᶠ[𝓝 x] fun _ => smoothField r (selfField v) x := by
  let F := smoothField r (selfField v)
  let U := coilState (Resolved.stepped_mem v zero_lt_one)
  let k := Mollifier.kernel p
  have c : Continuous F := (smooth_field p (self_local v)).continuous
  have z : selfField v ∘ Dilation.back 1 = selfField v := by
    ext a
    simp [Dilation.back]
  have a : ∀ᵐ x, k.blend U x = MaxwellGroup.magnetic (F x) := by
    filter_upwards [Resolved.field_ae v p zero_lt_one] with y hy
    rw [physical_convolution v zero_lt_one,z] at hy
    exact hy
  have b : ‖k.blend U‖^2 = ‖U‖^2 := by
    have j := (state_energy (coil_ae (Resolved.stepped_mem v zero_lt_one))).2
    conv_lhs at j => rw [z]
    exact (state_energy a).2.symm.trans (h.trans j)
  have unit : k.UnitAt r := Resolved.unit_kernel p
  have g (y : Space) (hy : ‖y‖ < r) := equality_moved k unit b y (Mollifier.positive p hy)
  have id := g 0 (by simpa)
  rw [moved_zero] at id
  refine Metric.eventually_nhds_iff.mpr ⟨r,p,?_⟩
  intro y hy
  let e := y-x
  have l := g e (by rwa [dist_eq_norm] at hy)
  conv_rhs at l => rw [← id]
  have w : F = fun z => F (z-e) := by
    apply (c.ae_eq_iff_eq volume (c.comp (continuous_id.sub continuous_const))).mp
    filter_upwards [a, (measurePreserving_sub_right volume e).quasiMeasurePreserving.ae a,
      moved_ae e (k.blend U)] with z mz mt mm
    apply magnetic_inj
    exact mz.symm.trans ((congrArg (fun W : MaxwellGroup.State => W z) l).trans (mm.trans mt))
  have j := congrFun w y
  rw [show y-e=x by unfold e; abel] at j
  exact j

end Virial
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
