/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftTrack

/-! # Mass and magnetic flux along trajectories staying in one layer -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Evolution

open Material WallVacuum

namespace Drift
open Interior

variable {Ω D E : Set Space} {P : ℝ → Space ≃ₜ Space} {I : Set ℝ}
    {μ p ρ γ t : ℝ} {B : Space → Space} {x : Space}
    {N : ℝ → Space → ℝ} {U G : ℝ → Space → Space}

namespace Track

private theorem inverse_stationary {A : ℝ → Space →L[ℝ] Space} {b : ℝ → Space}
    {L : Space →L[ℝ] Space} (p : ∀ᶠ s in 𝓝 t, (A s).IsInvertible)
    (a : HasDerivAt A (L.comp (A t)) t) (z : HasDerivAt b (L (b t)) t) :
    HasDerivAt (fun s => (A s).inverse (b s)) 0 t := by
  let y := fun s => (A s).inverse (b s)
  have q : DifferentiableAt ℝ y t :=
    (((p.self_of_nhds.contDiffAt_map_inverse (n:=1)).differentiableAt
      one_ne_zero).comp _ a.differentiableAt).clm_apply z.differentiableAt
  have e : (fun s => A s (y s)) =ᶠ[𝓝 t] b := by
    filter_upwards [p] with s hs
    exact congrArg (fun M : Space →L[ℝ] Space => M (b s)) hs.self_comp_inverse
  have k := (a.clm_apply q.hasDerivAt).unique (z.congr_of_eventuallyEq e)
  rw [ContinuousLinearMap.comp_apply,show A t (y t) = b t from e.self_of_nhds] at k
  have m : deriv y t = 0 := p.self_of_nhds.injective
    ((add_left_cancel (k.trans (add_zero _).symm)).trans (map_zero _).symm)
  exact m ▸ q.hasDerivAt

variable (h : Track Ω P I U) (s : System Ω I B μ p ρ γ N U G)

include h

private theorem at_zero {y : Space} (m : ∀ r ∈ I, P r y ∈ Ω) (h0 : 0 ∈ I) : y ∈ Ω := by
  simpa only [h.start,Homeomorph.refl_apply,id_eq] using m 0 h0

include s

theorem flux_constant (ht : t ∈ I) (hx : P t x ∈ Ω) :
    HasDerivAt (fun r => (F P r x).inverse (J P r x • G r (P r x))) 0 t := by
  have a := rate_F h.regular t x
  rw [h.gradient_rate ht hx s] at a
  refine inverse_stationary ?_ a (h.flux_rate ht hx s)
  filter_upwards [(rate_J h.regular t x).continuousAt.eventually
    (lt_mem_nhds (h.positive t ht x))] with r hr using invertible hr

variable (ht : t ∈ I) (m : ∀ r ∈ I, P r ((P t).symm x) ∈ Ω)
include ht m

theorem density_eq (k : Convex ℝ I) (h0 : 0 ∈ I) : N t x = density (P t) x := by
  let y := (P t).symm x
  have z := equal_of_stationary (z:=fun r => J P r y * N r (P r y)) k ht h0
    (fun r hr => h.density_path hr (m r hr) s)
  have q : J P 0 y = 1 := by simp [J,F,h.start,Homeomorph.refl,ContinuousLinearMap.det]
  rw [q,one_mul,h.start,Homeomorph.refl_apply,id_eq,(s.initial _ (at_zero h m h0)).1,
    show P t y = x from (P t).apply_symm_apply _] at z
  exact (inv_eq_of_mul_eq_one_right z).symm

theorem acceleration_eq (d : UniqueDiffWithinAt ℝ I t) :
    Interior.advect U U t x = spatialAcceleration P t x := by
  let y := (P t).symm x
  have r := h.path_rate ht (m t ht) (s.du t ht _ (m t ht))
  have b : HasDerivWithinAt (fun z => Material.velocity P z y)
      (Interior.advect U U t (P t y)) I t :=
    r.hasDerivWithinAt.congr (fun z hz => h.follows hz (m z hz)) (h.follows ht (m t ht))
  rw [show P t y = x from (P t).apply_symm_apply _] at b
  exact (b.derivWithin d).symm.trans
    ((rate_velocity h.regular t y).hasDerivWithinAt.derivWithin d)

theorem magnetic_eq (k : Convex ℝ I) (h0 : 0 ∈ I) : G t x = pushField (P t) B x := by
  let y := (P t).symm x
  have z := equal_of_stationary
    (z:=fun r => (F P r y).inverse (J P r y • G r (P r y))) k ht h0
    (fun r hr => h.flux_constant s hr (m r hr))
  have q : J P 0 y = 1 := by simp [J,F,h.start,Homeomorph.refl,ContinuousLinearMap.det]
  have a : F P 0 y = ContinuousLinearMap.id ℝ _ := by
    rw [F,h.start,Homeomorph.refl_apply,fderiv_id]
  rw [q,a,h.start,Homeomorph.refl_apply,id_eq,(s.initial _ (at_zero h m h0)).2,one_smul,
    ContinuousLinearMap.inverse_id,ContinuousLinearMap.id_apply,
    show P t y = x from (P t).apply_symm_apply _] at z
  have b := congrArg (F P t y) z
  change ((F P t y).comp (F P t y).inverse) _ = _ at b
  rw [(invertible (h.positive t ht y)).self_comp_inverse,ContinuousLinearMap.id_apply] at b
  change G t x = |J P t y|⁻¹ • F P t y (B y)
  rw [abs_of_pos (h.positive t ht y),← b,inv_smul_smul₀ (h.positive t ht y).ne']

end Track

end Drift

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
