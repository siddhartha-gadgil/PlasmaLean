/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWidthEdge

/-! # A uniform obstruction to shrinking the matched width with the radius -/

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

/-- Lower bound in the thin-layer limit obtained from the current jump
and the calibrated pressure at a single point. -/
def floor (J : Gaps u) (q : ℝ) (p : Space) :=
  127 * ‖u.weight p‖ / (4 * q * (28.8 + J.G p/8))

/-- Every smaller positive width is excluded throughout a sufficiently
thin relative layer. The bound is independent of all phase caps, the
stress family and the scattering rates. Its neighbourhood can depend
on the common relative stress constant M. -/
theorem barrier (J : Gaps u) (q₀ : 0 < q) (m : 0 ≤ M)
    {p : Space} (hp : p ∈ frontier (outsideRegion v))
    {c₀ : ℝ} (a : 0 < c₀) (s : c₀ < floor J q p) :
    ∃ δ > (0:ℝ), ∀ {w Λ : ℝ}, w/Λ ≤ δ →
    ∀ {c : ℝ} {x : Zone v.a c 1} {b : Family J x q M 10}
      {W : Set Space} {D : ℝ → Ray.MatrixField}, Loaded b W D w Λ → c₀ < w := by
  have j := J.last.nonnegative p
  have t := (lt_div_iff₀ (by positivity : 0 < 4*q*(28.8 + J.G p/8))).mp s
  have k : 0 < ‖u.weight p‖ :=
    pos_of_mul_pos_right ((by positivity : 0 < c₀ * (4*q*(28.8 + J.G p/8))).trans t)
      (by norm_num)
  let A (e : ℝ) := ‖u.weight p‖ - e
  let B (e : ℝ) := J.G p + e
  have z : ∀ᶠ e in 𝓝[>] (0:ℝ), c₀*q*((1+M*e)*(28.8+B e/8)) < 127*(A e/4) := by
    have h : Continuous (fun e => c₀*q*((1+M*e)*(28.8+B e/8))) := by unfold B; fun_prop
    have g : Continuous (fun e => 127*(A e/4)) := by unfold A; fun_prop
    refine eventually_nhdsWithin_of_eventually_nhds ((isOpen_lt h g).mem_nhds ?_)
    change c₀*q*((1+M*0)*(28.8+B 0/8)) < 127*(A 0/4)
    unfold A B
    linarith only [t]
  obtain ⟨ε,⟨e,n⟩,v⟩ := ((z.and self_mem_nhdsWithin).and
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds k))).exists
  have pn : 0 < ε := n
  have g : 0 < 28.8 + B ε/8 := by unfold B; positivity
  obtain ⟨δ,d,y⟩ := signal u hp (sub_pos.mpr v) (sub_lt_self _ pn)
  obtain ⟨R,f,h⟩ := edge J hp (lt_add_of_pos_right _ pn)
  refine ⟨min ε (min δ R),by positivity,?_⟩
  intro w Λ l c x b W D load
  have p₀ := div_pos load.width load.length
  obtain ⟨i,u⟩ := le_min_iff.mp l
  obtain ⟨l₁,l₂⟩ := le_min_iff.mp u
  obtain ⟨X,wX,w₁,w₂⟩ := y _ ⟨p₀,l₁⟩
  have bound : J.pressure (w/Λ) X ≤ 28.8 + B ε/8 := h _ ⟨p₀,l₂⟩ X wX
  have lower := (mul_le_mul_of_nonneg_left w₂ (by norm_num : (0:ℝ) ≤ 127)).trans
    (demand load m q₀ X w₁)
  have p := load.width
  by_contra! small
  refine e.not_ge (lower.trans ?_)
  exact mul_le_mul (mul_le_mul_of_nonneg_right small q₀.le)
    (mul_le_mul (add_le_add_right (mul_le_mul_of_nonneg_left i m) _)
      bound (pressure_nonneg J p₀ X) (by positivity))
    (mul_nonneg (by positivity) (pressure_nonneg J p₀ X)) (by positivity)

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
