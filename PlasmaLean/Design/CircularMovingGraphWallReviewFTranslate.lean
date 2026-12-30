/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewFBase

/-! # Strong L² continuity under translations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

namespace Audit

namespace Friedrichs
open Metric Convolution
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] {u : Space → E}

theorem translation (m : MemLp u 2 volume) :
    Tendsto (fun y : Space => eLpNorm (fun x => u (x-y) - u x) 2 volume)
      (𝓝 0) (𝓝 0) := by
  let T : Space → C(Space,Space) := fun y => ⟨fun x => x-y,continuous_id.sub continuous_const⟩
  have c : Continuous T := ContinuousMap.continuous_of_continuous_uncurry T
    (continuous_snd.sub continuous_fst)
  have p (y : Space) : MeasurePreserving (T y) volume volume :=
    measurePreserving_sub_right volume y
  let z := m.toLp u
  let F := fun y => Lp.compMeasurePreserving (T y) (p y) z
  have ct : Continuous F :=
    (continuous_const (y := z)).compMeasurePreservingLp c p (by norm_num)
  have e (y) : ⇑(F y) =ᵐ[volume] fun x => u (x-y) := by
    refine (Lp.coeFn_compMeasurePreserving z (p y)).trans ?_
    exact (p y).quasiMeasurePreserving.ae m.coeFn_toLp
  have z₀ : F 0 = z := by
    apply Lp.ext
    filter_upwards [e 0,m.coeFn_toLp] with x a b
    simpa [z,b] using a
  have h : Tendsto F (𝓝 0) (𝓝 z) := by
    rw [← z₀]
    exact ct.continuousAt
  apply ((Lp.tendsto_Lp_iff_tendsto_eLpNorm F u m).mp h).congr
  intro y
  exact eLpNorm_congr_ae ((e y).mono fun x hx => by simp only [Pi.sub_apply,hx])

end Friedrichs
end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
