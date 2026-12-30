/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedFree

/-! # Uniform first-stop lifetime for the resolved current launch -/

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
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

variable {τ β c ε T M R P₀ K₀ w Λ N Q L F δ C₀ : ℝ}
    {v : Device τ β} {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {P : Parameters} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}
    {e : ℝ} {k : MaxwellGroup.Kernel} {f₀ : Total} {u₀ : MaxwellGroup.State}
variable {pw : 0 < w} {pl : 0 < Λ} {p : 0 ≤ T}
    {h : ∀ i, Measurable (rate i)}

open Pulse.Retarded

theorem Run.caps (r : Run v pw pl e T p P P₀ R N Q L s f₀ k h δ)
    (b : LaunchCap.Bounds v.v v.H C₀) (ql : Q ≤ L) (unit : k.UnitAt ε) (pd : 0 < δ) :
    Caps r.pulse (stopBudget P T N) C₀ L T := by
  have bd (t : ℝ) (ht : t ∈ Icc 0 r.time) : P.A+t*N ≤ P.A+T*N :=
    add_le_add_right (mul_le_mul_of_nonneg_right (ht.2.trans r.le) r.source.safe.growth) _
  refine ⟨r.le,ql,fun t ht => (bd t ht).trans (le_max_left _ _),?_,r.support,pd,
    b.background unit r.background⟩
  exact fun t ht => (add_le_add_left (mul_le_mul_of_nonneg_left (bd t ht)
    r.source.safe.loss) _).trans (le_max_right _ _)


/-- Uniform lower lifetime, before requiring any comparison with a
limiting radial gas. The width and correction are unrestricted here. -/
theorem lifetime (b : LaunchCap.Bounds v.v v.H C₀)
    (pt : 0 < T) (ql : Q < L) (h : ∀ i, Measurable (rate i))
    (sg : Pulse.Sample.Singular L rate) (P : Parameters) (N e : ℝ) :
    ∃ B σ : ℝ, 0 ≤ B ∧ 0 < σ ∧ σ ≤ T ∧ ∀ᶠ Λ : ℝ in atTop,
      ∀ {w : ℝ} {pw : 0 < w} {pl : 0 < Λ} {P₀ R : ℝ} {s : Sensors}
        {f₀ : Total} {δ ε : ℝ} {k : MaxwellGroup.Kernel},
      k.UnitAt ε → 0 < δ →
      ∀ r : Run v pw pl e T pt.le P P₀ R N Q L s f₀ k h δ,
        σ ≤ r.time ∧ ∀ t ∈ Icc 0 r.time,
          size k r.pos.le (prefixHistory r.le r.u) C₀ t ≤ B := by
  obtain ⟨F,_,d⟩ := uniform_free v pt
  obtain ⟨B,pb,z⟩ := field_uniform masses_pos (charges e) h sg (stopBudget P T N) C₀ T
    (P.loss+shift P) F
  refine ⟨B,min T ((L-Q)/(1+‖charges e‖*B)),pb,lt_min pt
    (div_pos (sub_pos.mpr ql) (by positivity)),min_le_left _ _,?_⟩
  filter_upwards [d] with Λ v₀ w pw pl P₀ R s f₀ δ ε k unit pd r
  have f := v₀ pw pl k ε unit
  have j := z (r.caps b ql.le unit pd) r.prepared.2.2 unit
    (fun t ht => f t (Icc_subset_Icc_right r.le ht))
  exact ⟨stop_lower r.stop j,j⟩

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
