/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingMetricMatch
public import PlasmaLean.Design.CircularJumpGeometry

/-! # Realization of a metric period with its chosen potential and labels -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Metric

open Set PlasmaLean.Circular.Construction.Flow Persist
open scoped RealInnerProductSpace
namespace MetricSheet

variable {t m M β : ℝ} (S : MetricSheet t m M β) {K B : Map3} {x y b : ℝ}

theorem trace_labels (eq : S.g = induced K B) (seed : MarkedSeed K B x β)
    (G : TiltGraph (S.g.H t) (S.g.V t) (1/2) 2 y b)
    (inside : ∀ z, (z,G.mom z) ∈ S.U.S)
    (af : AnalyticOnNhd ℝ G.F univ) (aa : AnalyticOnNhd ℝ G.A univ) :
    ∃ tr : WindingTrace K B t y S.r b, tr.F = G.F ∧ tr.A = G.A ∧ tr.X = surfaceGrad K G.F := by
  have safe : ∀ z, (z,G.mom z) ∈ S.g.safe t S.r := by rwa [← S.safe]
  clear inside
  have hc : ∀ z, 0 < S.g.c z := by rw [eq]; exact (induced_pos (B := B) seed.imm).1
  have wind := MetricData.winding hc S.pos G safe
  generalize S.g = g at G wind eq af aa ⊢
  subst g
  obtain ⟨tr,f,a⟩ := AffineSurface.realizeWithLabels seed wind af aa
  refine ⟨tr,f,a,?_⟩
  rw [← f]
  funext z
  obtain ⟨⟨v,hv⟩,dual⟩ := surfaceGrad_spec (F := tr.F) (seed.imm z)
  obtain ⟨s,u,_,e,_⟩ := tr.flow z
  have orth : ⟪tr.X z - surfaceGrad K tr.F z,fderiv ℝ K z ((s,u)-v)⟫ = 0 := by
    rw [inner_sub_left,tr.dual,dual,sub_self]
  rw [map_sub,e,hv] at orth
  exact sub_eq_zero.mp (inner_self_eq_zero.mp orth)

theorem trace (eq : S.g = induced K B) (seed : MarkedSeed K B x β)
    (h : S.absolute.AnalyticPeriod y 0) : Nonempty (WindingTrace K B t y S.r 0) := by
  obtain ⟨G,w,f,a⟩ := h
  obtain ⟨tr,_⟩ := S.trace_labels eq seed G w f a
  exact ⟨tr⟩

end MetricSheet
end PlasmaLean.Circular.CoilControl.Newton
