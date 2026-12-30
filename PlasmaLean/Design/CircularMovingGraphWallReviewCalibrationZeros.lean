/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationMonotone

/-! # The transverse roots form a continuous descending height on each torus -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Calibration
open Audit
open scoped Classical ENNReal NNReal
open FiniteLift WallVacuum

namespace Geometry
open Audit.Custom

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {W P : Set Space}
    {b : Audit.Custom.Normal Ψ i} {g f : Label} {r s d : ℝ} {p q : Plane} {x : Space}

namespace Travel
variable {V : Space → Space} {Φ : Space ≃ₜ Space} {A : Space → ℝ} {K L t : ℝ}

structure Root (b : Audit.Custom.Normal Ψ i) (A : Space → ℝ) (Φ : Space ≃ₜ Space)
    (d : ℝ) (g : Label) : Prop where
  small : Small b g
  fit : ∀ p, |g p| < d
  vanishes : ∀ p, detector A Φ Ψ i p (g p) = 0

private theorem continuous_roots {F : Plane → ℝ → ℝ} {g : Label}
    (c : ∀ t, Continuous (fun p => F p t))
    (m : ∀ p, StrictMonoOn (F p) (Icc (-d) d))
    (l : ∀ p, |g p| < d) (e : ∀ p, F p (g p) = 0) : Continuous g := by
  refine continuous_iff_continuousAt.mpr fun x => tendsto_order.mpr ⟨?_,?_⟩
  · intro r hr
    obtain ⟨t,ht,lt⟩ := exists_between (max_lt hr (abs_lt.mp (l x)).1)
    have b : t ∈ Icc (-d) d :=
      ⟨((max_lt_iff.mp ht).2).le,(lt.trans (abs_lt.mp (l x)).2).le⟩
    have h : F x t < 0 := (m x b (abs_le.mp (l x).le) lt).trans_eq (e x)
    filter_upwards [(c t).continuousAt.eventually (gt_mem_nhds h)] with y hy
    exact (max_lt_iff.mp ht).1.trans
      (((m y).lt_iff_lt b (abs_le.mp (l y).le)).mp (hy.trans_eq (e y).symm))
  intro r hr
  obtain ⟨t,ht,lt⟩ := exists_between (lt_min hr (abs_lt.mp (l x)).2)
  have b : t ∈ Icc (-d) d :=
    ⟨((abs_lt.mp (l x)).1.trans ht).le,(lt_min_iff.mp lt).2.le⟩
  have h : 0 < F x t := (e x).symm.trans_lt (m x (abs_le.mp (l x).le) b ht)
  filter_upwards [(c t).continuousAt.eventually (lt_mem_nhds h)] with y hy
  exact (((m y).lt_iff_lt (abs_le.mp (l y).le) b).mp
    ((e y).trans_lt hy)).trans (lt_min_iff.mp lt).1

theorem Gauge.zeros (a : Gauge b A L d) (v : Speed V K) (j : MapAt V s Φ)
    (k : L*(|s| * K) < d) (n : |s| * K ≤ 1/8) :
    ∃ g, Root b A Φ d g := by
  let F := detector A Φ Ψ i
  have m := a.strict v j k n
  have ex (p : Plane) : ∃ t : ℝ, |t| < d ∧ F p t = 0 := by
    have c : Continuous (F p) :=
      a.c.continuous.comp (Φ.symm.continuous.comp
        ((line_smooth a.reg i).continuous.comp (continuous_id'.prodMk continuous_const)))
    have r := a.small
    have u : F p (-d) < 0 := by
      have l : |(-d)| ≤ d := (abs_of_neg (neg_lt_zero.mpr r)).le.trans_eq (neg_neg _)
      have h := (abs_le.mp (a.travel v j p l)).2
      unfold F
      linarith only [k,h]
    have w : 0 < F p d := by
      have h := (abs_le.mp (a.travel v j p (abs_of_pos r).le)).1
      unfold F
      linarith only [k,h]
    obtain ⟨t,h,e⟩ := intermediate_value_Icc (neg_le_self r.le) c.continuousOn
      (show (0:ℝ) ∈ Icc (F p (-d)) (F p d) from ⟨u.le,w.le⟩)
    exact ⟨t,abs_lt.mpr ⟨h.1.lt_of_ne (fun y => u.ne (y ▸ e)),
      h.2.lt_of_ne (fun y => w.ne' (y ▸ e))⟩,e⟩
  choose g l e using ex
  have ct (r : ℝ) : Continuous (fun p => F p r) :=
    a.c.continuous.comp (Φ.symm.continuous.comp
      ((line_smooth a.reg i).continuous.comp (continuous_const.prodMk continuous_id')))
  refine ⟨g,⟨continuous_roots ct m l e,?_,fun p => (l p).trans a.inside⟩,l,e⟩
  intro p q z
  apply (m p).injOn (abs_le.mp (l p).le) (abs_le.mp (l q).le)
  have x : F p (g q) = F q (g q) := by unfold F detector; rw [descends Ψ _ z]
  exact (e p).trans ((x.trans (e q)).symm)

end Travel

end Geometry

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
