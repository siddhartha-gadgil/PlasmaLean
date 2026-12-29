/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedProbe

/-! # Uniform Maxwell bounds for arbitrary layer width -/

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

theorem initial_bound (bd : LaunchCap.Bounds v.v v.H C₀) (pw : 0 < w) (pl : 0 < Λ) :
    ∀ᵐ x, ‖field v pw pl x‖ ≤ C₀ := by
  let k := Mollifier.kernel pw
  let f := coilState (stepped_mem v pl)
  filter_upwards [k.blend_observe f] with x e
  change ‖k.blend f x‖ ≤ C₀
  rw [e,MaxwellGroup.Kernel.observe]
  have i := ((integrable_comp_sub_left (fun z => ‖k.f z‖) x).mpr (CapLocal.kernel_int k)).mul_const C₀
  refine (norm_integral_le_of_norm_le i ?_).trans ?_
  · filter_upwards [coil_ae (stepped_mem v pl)] with y h
    change f y = _ at h
    rw [norm_smul,h]
    exact mul_le_mul_of_nonneg_left (bd.step _) (norm_nonneg _)
  rw [integral_mul_const,integral_sub_left_eq_self (fun z => ‖k.f z‖),
    (show (∫ y, ‖k.f y‖) = 1 from (unit_kernel pw).l1),one_mul]

theorem uniform_free (v : Device τ β) (pt : 0 < T) :
    ∃ B ≥ 0, ∀ᶠ Λ : ℝ in atTop, ∀ {w : ℝ} (pw : 0 < w) (pl : 0 < Λ),
      LaunchCap.FreeEstimate B T (field v pw pl) := by
  obtain ⟨X,px,f⟩ := Sheet.wall_electric v.wall pt
  obtain ⟨Y,_,g⟩ := Sheet.wall_magnetic v.wall pt
  refine ⟨max X Y,px.trans (le_max_left ..),?_⟩
  filter_upwards [f,g] with Λ i j w pw pl k h hk s hs z
  have a := i _ (coil_ae (stepped_mem v pl)) k h hk s hs
  have b := j _ (coil_ae (stepped_mem v pl)) k h hk s hs
  exact ⟨(probe_bound _ (unit_kernel pw) k s z readE a).trans (le_max_left ..),
    (probe_bound _ (unit_kernel pw) k s z readB b).trans (le_max_right ..)⟩

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
