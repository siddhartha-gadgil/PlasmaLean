/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteReactionModel

/-! # Removing the momentum cap from measured physical weak equations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute


open PhaseMoment

namespace ReactionLaw

variable {k R : ℝ} {W : Set Space}
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [CompleteSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]

omit [CompleteSpace G] in
theorem major {f : PhaseMoment.Field G} (a : Major R f) (k n : ℝ) :
    Major R (pull k n f) := by
  obtain ⟨b,h,v⟩ := a.bound
  refine ⟨?_, fun p => ‖n‖ * b p,h.const_mul _,?_⟩
  · have m : Measurable (fun z : (ℝ × Space) × Space =>
        ((z.1.1/k,back k z.1.2),z.2)) :=
      (((measurable_fst.fst.div_const k).prodMk
        ((back_meas k).comp measurable_fst.snd)).prodMk measurable_snd)
    exact measurable_const.smul (a.meas.comp m)
  · intro t x
    filter_upwards [v (t/k) (back k x)] with p e
    rw [pull,norm_smul]
    exact mul_le_mul_of_nonneg_left e (norm_nonneg _)

/-- First integrate in momentum, avoiding a joint choice of representatives
of the local L¹ classes. -/
def test (f : PhaseMoment.Field G) (L : Space → G →L[ℝ] ℝ) (t : ℝ) :=
  ∫ x, L x (∫ p, f t x p)

def Represents (R : ℝ) (f g : PhaseMoment.Field G) :=
  ∀ t x, ∀ᵐ p ∂volume, f t x p = (ball 0 R).indicator (g t x) p

theorem Represents.test_eq {f g : PhaseMoment.Field G} (r : Represents R f g) (m : Major R g)
    {L : Space → G →L[ℝ] ℝ} (c : Continuous L) (s : HasCompactSupport L) (t : ℝ) :
    test f L t = tested R g L t := by
  rw [test,m.test c s]
  apply integral_congr_ae
  filter_upwards with x
  rw [integral_congr_ae (r t x),integral_indicator measurableSet_ball]
  rfl

def Full (W : Set Space) (T : ℝ) (d s : PhaseMoment.Field ℝ) (j : PhaseMoment.Field Space) :=
  ∀ g : Space → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ W →
    ∀ u ∈ Icc (0:ℝ) T, ∀ v ∈ Icc (0:ℝ) T,
    test d (scalar g) v - test d (scalar g) u =
      ∫ t in u..v, test s (scalar g) t + test j (fderiv ℝ g) t

theorem full {d s f h : PhaseMoment.Field ℝ} {j w : PhaseMoment.Field Space} {T : ℝ}
    (rd : Represents R d f) (rs : Represents R s h) (rj : Represents R j w)
    (md : Major R f) (ms : Major R h) (mj : Major R w) (a : Weak W T R f h w) :
    Full W T d s j := by
  intro g c u b x px y py
  have e : Continuous (scalar g) := c.continuous.smul continuous_const
  have v : HasCompactSupport (scalar g) := u.smul_right
  simp_rw [rd.test_eq md e v,rs.test_eq ms e v,
    rj.test_eq mj (c.continuous_fderiv (by simp)) (u.fderiv ℝ)]
  exact a g c u b x px y py

end ReactionLaw

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
