/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptTransmit

/-! # Resolution at the moving observation points -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open MaxwellGroup MaxwellGroup.Kirchhoff
open scoped RealInnerProductSpace ContDiff Interval

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace
open PolynomialField Vacuum Design.RationalStellarator Stress
open CoilControl.Newton Sheet
namespace Prompt

open MaxwellGroup.Kernel Bath.Burn.Rel.Flight.Species
variable {W : State} {C : Space → Space} {k : ℝ → MaxwellGroup.Kernel}

def measured (k : ℝ → MaxwellGroup.Kernel) (W : State) (t : ℝ) := probe (k t) W

theorem measured_trace (u : ∀ᵐ x, W x = magnetic (C x))
    (p : ∀ t : ℝ, 0 < t → (k t).UnitAt (t^2))
    {x v b : Space} (h : Trace C x v b) :
    Tendsto (fun t => measured k W t (x + t • v)) (𝓝[>] 0) (𝓝 b) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  filter_upwards [short_time,h.ball (half_pos e)] with t ht f
  rw [dist_eq_norm]
  exact (probe_close u (p t ht.1) (ae_of_all _ f)).trans_lt (half_lt_self e)

theorem measured_regular (u : ∀ᵐ x, W x = magnetic (C x))
    (p : ∀ t : ℝ, 0 < t → (k t).UnitAt (t^2))
    (r : ∀ᵐ x, ContinuousAt C x) :
    ∀ᵐ x, ∀ v : Space, Tendsto (fun t : ℝ =>
      measured k W t (x - t • v) - measured k W t (x + t • v)) (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [r] with x hx v
  have a := measured_trace u p (trace_cont hx (-v))
  have b := measured_trace u p (trace_cont hx v)
  simpa only [smul_neg,← sub_eq_add_neg,sub_self] using a.sub b

def Follows (C : Space → Space) (b : Face) :=
  ∀ q v, 0 < ⟪b.n q,v⟫ → ∃ X Y : Space,
    Trace C (b.F q) v X ∧ Trace C (b.F q) (-v) Y ∧ X - Y = b.J q

theorem measured_faces (u : ∀ᵐ x, W x = magnetic (C x))
    (p : ∀ t : ℝ, 0 < t → (k t).UnitAt (t^2)) {b : Face} (r : Follows C b) :
    b.Traces (measured k W) := by
  intro q v s
  obtain ⟨X,Y,d,e,f⟩ := r q v s
  simpa only [smul_neg,← sub_eq_add_neg,f] using (measured_trace u p d).sub (measured_trace u p e)

end Prompt
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
