/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdCurrentPrice

/-! # A common modulus for both smoothed launch faces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Pulse Pulse.Exterior Column Mollifier
open scoped Pointwise

namespace WallPhysical
namespace Width
variable {τ β c w Λ L M e : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {u : Traces v} {J : Gaps u} {W : Set Space}
    {r R Rₘ C K P q l η : ℝ} {j : Space} {S : Ray.MatrixField}
    {D : ℝ → Ray.MatrixField}
    {a : Preparation} {N : ℝ} {z : Zone a c N}

open InnerProductSpace Mollifier.Residual

variable {t ξ G : ℝ} {g : ℝ → ℝ}

/-- These radius tests use only local geometry and the chosen pressure
extensions. A modulus may be supplied through the preceding Lipschitz lemmas. -/
theorem small_patch (J : Gaps u) (h : t < 1) (p : 0 < ξ) :
    ∃ δ > (0:ℝ), ∀ r ∈ Ioc (0:ℝ) δ, PatchControl J r t ξ := by
  obtain ⟨d,e,q⟩ := v.v.dom.ci.exists_cthickening_subset_open v.v.dom.oo v.v.nested
  obtain ⟨i,pi,ai⟩ := acute u.first h
  obtain ⟨o,po,ao⟩ := acute u.last h
  obtain ⟨L,l,f⟩ := J.first.lipschitz
  obtain ⟨M,m,g⟩ := J.last.lipschitz
  refine ⟨min (d/2) (min i (min o (min (ξ/(2*L)) (ξ/(2*M))))),by positivity,?_⟩
  intro r hr
  have k := hr.2
  simp only [le_min_iff] at k
  obtain ⟨a,b,c,u,w⟩ := k
  exact ⟨(cthickening_mono (by linarith only [a] : 2*r ≤ d) _).trans q,
    ai r ⟨hr.1,b⟩,ao r ⟨hr.1,c⟩,
    jump_lipschitz l.le (fun x y => f y x) ((le_div_iff₀' (by positivity)).mp u),
    jump_lipschitz m.le (fun x y => g y x) ((le_div_iff₀' (by positivity)).mp w)⟩

theorem PatchControl.universal (d : PatchControl J r 0.99 1)
    (p : 0 < r) (h : Scale g C) (k : C ≤ 61.2) : CurrentPrice J g r 9.54 := by
  refine d.current (K:=71) h p (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_
  exact (pow_le_pow_left₀ h.pos.le k 2).trans (by norm_num)

theorem universal_current (J : Gaps u) :
    ∃ δ > (0:ℝ), ∀ r ∈ Ioc (0:ℝ) δ, CurrentPrice J cold r 9.54 := by
  obtain ⟨δ,t,d⟩ := small_patch J (by norm_num : (0.99:ℝ) < 1) (by norm_num : (0:ℝ) < 1)
  exact ⟨δ,t,fun r p => (d r p).universal p.1 scale_cold (by norm_num)⟩

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
