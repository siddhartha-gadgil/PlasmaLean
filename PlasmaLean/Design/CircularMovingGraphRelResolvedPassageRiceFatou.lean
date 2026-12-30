/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceVariation

/-! # Upper bound by the spatial variation of smooth cutoffs -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
namespace Matched
namespace Resolved
namespace Orbit
namespace Magnetic
namespace Passage

namespace Rice

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain Gross.Tree.Kinetic
open scoped Classical

variable {W D A : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}

open Gross.Tree Gross.Transition

variable {f : Space → ℝ} {σ : ℝ}

theorem variation_price (d : Cuts.Regular D) (p : Dynamics D y i P)
    (c : ContDiff ℝ ∞ f) :
    ∀ᵐ z ∂P, ∀ n : ℕ, ENNReal.ofReal (changes 1 (fun t => f (particlePosition z t)) n)
      ≤ SurfaceExit.accrued (SurfaceExit.charge i f) I z := by
  obtain ⟨_,m,g⟩ := Maximal.regularity d (scalar_mem y i c)
  filter_upwards [crossing_bound p c, Maximal.to_accrued p.toProcess m.neg g.neg]
    with z j k n
  refine (ENNReal.ofReal_le_ofReal (j n)).trans (k.trans_le ?_)
  change SurfaceExit.accrued (SurfaceExit.charge i f) (Ioc 0 10) z ≤ _
  apply lintegral_mono_set
  exact inter_subset_inter Subset.rfl Ioc_subset_Icc_self

open Mollifier

theorem upper (d : Cuts.Regular D) (a : Cuts.Regular A) (o : IsOpen A)
    (k : Bornology.IsBounded A) (p : Dynamics D y i P) {C : ℝ≥0∞}
    (h : ∀ᶠ δ in 𝓝[>] (0:ℝ), (∫⁻ t in I, ∫⁻ s,
      SurfaceExit.charge i (fun w => σ * fraction δ A w) s ∂Kinetic.sample D y i t) ≤ C) :
    (∫⁻ z, passages A σ z ∂P) ≤ C := by
  let δ (n : ℕ) := (1:ℝ)/(n+1)
  have l : Tendsto δ atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => show 0 < δ n by unfold δ; positivity⟩
  let f (n : ℕ) (w : Space) := σ * fraction (δ n) A w
  have r (n : ℕ) : ContDiff ℝ ∞ (f n) :=
    contDiff_const.mul (smooth_fraction k (show 0 < δ n by unfold δ; positivity))
  let cost n := SurfaceExit.accrued (SurfaceExit.charge i (f n)) I
  have c (n : ℕ) := SurfaceExit.charge_meas (i:=i) ((r n).of_le (by simp))
  have m (n : ℕ) : Measurable (cost n) := SurfaceExit.accrued_meas (c n)
  refine le_trans (b:=∫⁻ z, liminf (fun n => cost n z) atTop ∂P) ?_ ?_

  · refine lintegral_mono_ae ?_
    filter_upwards [avoid_grid a p.toProcess,
      ae_all_iff.mpr (fun n => variation_price d p (r n))] with z h q
    apply iSup_le
    intro n
    refine le_liminf_of_le (h:=?_)
    filter_upwards [l.eventually (grid_eventually o h n σ)] with j v
    rw [v]
    exact q j n
  refine (lintegral_liminf_le m).trans (liminf_le_of_frequently_le (Eventually.frequently ?_))
  filter_upwards [l.eventually h] with n j
  dsimp only [cost]
  rw [SurfaceExit.occupation p.toProcess measurableSet_Icc Subset.rfl (c n)]
  exact j

end Rice
end Passage
end Magnetic
end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
