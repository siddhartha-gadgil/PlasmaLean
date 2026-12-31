/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWidthDevice

/-! # Uniform realizability at the exact thickness threshold -/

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

/-- All launch constants are fixed before either scale or the matrix field.
The coefficient C in this structure is the one for the even part. -/
structure Ready (J : Gaps u) (z : Zone a c N) (q M δ w₀ Rₘ C K D : ℝ) : Prop where
  range : δ ∈ Ioc (0:ℝ) 1
  positive : 0 < w₀ ∧ 0 < Rₘ ∧ 0 < C ∧ 0 < K ∧ 0 < D
  improve : ∀ {r : ℝ}, r ∈ Ioc (0:ℝ) δ → ∀ S, Correction J r M S →
    threshold J z q r S ∈ Ioc (0:ℝ) (w₀ / 2)
  realize : ∀ {w L : ℝ}, 0 < w → 0 < L → w/L ≤ δ → ∀ S, Correction J (w/L) M S →
    ((∀ p, 0 ≤ Matched.launch z q (J.state w L S) p) ↔ threshold J z q (w/L) S ≤ w) ∧
    (threshold J z q (w/L) S ≤ w → LaunchResult J z q w L Rₘ (2*C) K D S)

theorem ready (J : Gaps u) (z : Zone a c N) (p : 0 < q) (M : ℝ) :
    ∃ δ w₀ Rₘ C K D : ℝ, Ready J z q M δ w₀ Rₘ C K D := by
  obtain ⟨η,Rₘ,C,h⟩ := calibration (calibrated z) p
  obtain ⟨R,ε,A,pr,pe,_,f⟩ := J.valid M
  let B := maximum 32 28.8 A
  have pb : 0 < B := maximum_pos ..
  obtain ⟨D,pd,s⟩ := agreement z pb
  let δ := min (min 1 ε) (min (R/2) (η/B))
  have y := h.tol
  have d : δ ∈ Ioc (0:ℝ) 1 :=
    ⟨by unfold δ; positivity,(min_le_left _ _).trans (min_le_left _ _)⟩
  have k {r : ℝ} (e : r ≤ δ) : r ≤ ε ∧ r < R ∧ B*r ≤ η := by
    obtain ⟨g,t⟩ := le_min_iff.mp e
    obtain ⟨j,l⟩ := le_min_iff.mp t
    exact ⟨(le_min_iff.mp g).2, j.trans_lt (half_lt_self pr),
      (mul_comm _ _).trans_le ((le_div_iff₀ pb).mp l)⟩
  refine ⟨δ,sufficient A η,Rₘ,C,B*ceiling,D,d,
    ⟨h.sufficient_pos A,h.radius,h.cap,mul_pos pb ceiling_pos,pd⟩,?_,?_⟩
  · intro r t S b
    obtain ⟨i,j,l⟩ := k t.2
    exact h.improve (f r ⟨t.1,i⟩ S b) t.1 j l
  intro w L pw pl t S b
  obtain ⟨i,j,l⟩ := k t
  have a := f (w/L) ⟨div_pos pw pl,i⟩ S b
  have g := h.test a pw pl j l
  refine ⟨g,?_⟩
  intro r
  have a₁ := a.dilate pl
  have a₂ := a₁.layers pw (by rw [mul_comm]; exact (div_lt_iff₀ pl).mp j)
    pl (by norm_num) (by norm_num)
  obtain ⟨w₁⟩ := (h.layers a₂ (minimum_pos (by norm_num) (by norm_num)) pb pw pl l).1 (g.mpr r)
  have a₃ := s _ w L _ _ q pw pl a₂
  exact ⟨⟨w₁,J.maxwell pw pl w₁⟩,fun _ _ e => bulk_agreement a₁ pw
    (placements pl u.support) a₃ e,physical_smooth v pw pl,physical_div v pw pl,
    fun _ e => ⟨physical_unchanged pw pl e,physical_off pw pl u e⟩⟩

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
