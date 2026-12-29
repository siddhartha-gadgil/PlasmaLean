/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorEulerian

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.ConeWeight
public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Energy
public import Mathlib.Analysis.ODE.Gronwall

/-! # Differentiation on compact sections of an open spacetime domain -/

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

namespace Interior

namespace Cone

open TauCeti TauCeti.SymmetricHyperbolic

variable {K : Set Space} {t T c L R ε : ℝ} {a x : Space}
    {E : ℝ → Space → ℝ} {V : ℝ → Space → Space}

/-- The partial time derivative in a spacetime chart. -/
def dt (E : ℝ → Space → ℝ) (t : ℝ) (x : Space) :=
  fderiv ℝ (Function.uncurry E) (t,x) (1,0)

theorem has_dt (d : DifferentiableAt ℝ (Function.uncurry E) (t,x)) :
    HasDerivAt (fun s => E s x) (dt E t x) t :=
  d.hasFDerivAt.comp_hasDerivAt t (l := Function.uncurry E)
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))

theorem dt_continuous (h : ContDiffAt ℝ 1 (Function.uncurry E) (t,x)) :
    ContinuousAt (Function.uncurry (dt E)) (t,x) :=
  (h.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const

theorem section_cont {Z : Type*} [TopologicalSpace Z] {g : ℝ → Space → Z}
    (h : ∀ x ∈ K, ContinuousAt (Function.uncurry g) (t,x)) :
    ContinuousOn (g t) K :=
  fun x hx => ((h _ hx).comp (x:=x)
    (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt

/-- No smoothness away from this compact time section is needed. -/
theorem integral_rate (k : IsCompact K)
    (h : ∀ x ∈ K, ContDiffAt ℝ 1 (Function.uncurry E) (t,x)) :
    IntegrableOn (dt E t) K ∧
      HasDerivAt (fun s => ∫ x in K, E s x) (∫ x in K, dt E t x) t := by
  let Ω := {z | ContDiffAt ℝ 1 (Function.uncurry E) z}
  have o : IsOpen Ω :=
    isOpen_iff_mem_nhds.mpr fun _ hz => ContDiffAt.eventually hz (by simp)
  have a : {t} ×ˢ K ⊆ Ω := by
    rintro ⟨s,x⟩ ⟨rfl : s = t,hx⟩
    exact h x hx
  obtain ⟨U,W,u,_,p,l,sub⟩ := generalized_tube_lemma isCompact_singleton k o a
  obtain ⟨r,pr,j⟩ := nhds_basis_closedBall.mem_iff.mp (u.mem_nhds (p (mem_singleton t)))
  have q : closedBall t r ∈ 𝓝 t := closedBall_mem_nhds _ pr
  have d (s) (hs : s ∈ closedBall t r) (x) (hx : x ∈ K) :
      ContDiffAt ℝ 1 (Function.uncurry E) (s,x) := sub ⟨j hs,l hx⟩
  have c : ContinuousOn (Function.uncurry (dt E)) (closedBall t r ×ˢ K) :=
    fun z hz => (dt_continuous (d _ hz.1 _ hz.2)).continuousWithinAt
  obtain ⟨B,b⟩ := ((isCompact_closedBall t r).prod k).exists_bound_of_continuousOn c
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict K)
    (F := E) (F' := dt E) (bound := fun _ => B) q
  · filter_upwards [q] with s hs
    exact (section_cont (g := E) (fun x hx => (d s hs x hx).continuousAt)).aestronglyMeasurable
      k.measurableSet
  · exact (section_cont (g := E) (fun x hx => (h x hx).continuousAt)).integrableOn_compact k
  · exact (section_cont (g := dt E) (fun x hx =>
      dt_continuous (h x hx))).aestronglyMeasurable k.measurableSet
  · exact (ae_restrict_mem k.measurableSet).mono fun x hx s hs => b (s,x) ⟨hs,hx⟩
  · exact integrableOn_const k.measure_lt_top.ne
  exact (ae_restrict_mem k.measurableSet).mono fun x hx s hs =>
    has_dt ((d s hs x hx).differentiableAt one_ne_zero)

end Cone

end Interior

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
