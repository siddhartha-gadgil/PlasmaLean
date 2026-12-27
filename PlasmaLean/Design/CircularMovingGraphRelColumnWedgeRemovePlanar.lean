/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgeRemoveGradient

/-! # Exact three-dimensional transport along the planar lifted field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal RealInnerProductSpace Convolution

namespace Wedge.Remove

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {r : Realization T e M P D Z L d par angle H l r₀}
    {i : Fin 6} {α R ε h b U : ℝ} {K : Set Space} (s : Setup r i α R)

def planar (r : Realization T e M P D Z L d par angle H l r₀) (i : Fin 6) : Domain → Point :=
  field (masses i) (charges e i) (fun z => signalE r (z.1,z.2 2))
    (fun z => signalB r (z.1,z.2 2))

theorem planar_measurable (r : Realization T e M P D Z L d par angle H l r₀) (i : Fin 6) :
    Measurable (planar r i) := by
  have v : Measurable (fun z : Domain => Average.V (masses i) z.2.2) :=
    ((Average.V_smooth (masses_pos i)).continuous.comp proj.continuous).measurable
  have n : Measurable (fun z : ℝ × Space => (z.1,z.2 2)) := by fun_prop
  have m : Measurable (fun z : Domain => (planar r i z).2) := by
    unfold planar
    exact field_measurable (masses_pos i) (charges e i)
      ((signal_meas r).1.comp n) ((signal_meas r).2.comp n)
  have u : Measurable (fun z : Domain => (planar r i z).1) := v
  exact u.prodMk m

theorem planar_bound (z : Domain) (t : z.1 ∈ Icc 0 T) :
    ‖(planar r i z).2‖ ≤ s.B :=
  (true_bound r i (x := (z.1,z.2.1 2)) t z.2.2).trans s.force

theorem planar_action (ε : ℝ) (p : 0 < h) (z : Domain) (u : z.2.2 ≠ 0) :
    action (planar r i) (diffusive (angle i)) (lift s ε h) z =
      operator r i (s.zeta ε h) (z.1,z.2.1 2) z.2.2 := by
  have j : DifferentiableAt ℝ (s.zeta ε h) (flat z) :=
    (s.smooth ε p (z.1,z.2.1 2) (norm_pos_iff.mpr u)).differentiableAt (by simp)
  have k : fderiv ℝ (lift s ε h) z = (fderiv ℝ (s.zeta ε h) (flat z)).comp flat :=
    (j.hasFDerivAt.comp z flat.hasFDerivAt).fderiv
  rw [action,k]
  rfl

theorem planar_m23 (a : 0 < ε) (b : ε ≤ 1) (p : 0 < h) (q : h ≤ ε)
    (z : Domain) (t : z.1 ∈ Icc 0 T) (j : |z.2.1 2| < z.1)
    (u : z.2.2 ≠ 0) (v : ‖z.2.2‖ ≤ R) :
    |action (planar r i) (diffusive (angle i)) (lift s ε h) z| ≤
      2*s.cut.bound*w ε ‖z.2.2‖ := by
  rw [planar_action s ε p z u]
  exact s.smooth_bound t j a b p q (norm_pos_iff.mpr u) v

theorem measurable_stream {V : Domain → Point} (m : Measurable V) (φ : Domain → ℝ) :
    Measurable (fun z => fderiv ℝ φ z (1,V z)) :=
  (continuous_fst.clm_apply continuous_snd).measurable.comp
    ((measurable_fderiv ℝ φ).prodMk (measurable_const.prodMk m))

theorem measurable_lap (ε : ℝ) (p : 0 < h) :
    Measurable (fun z : Domain => AngleTest.lap (sliceP (lift s ε h) z) z.2.2) := by
  change Measurable (fun z : Domain => AngleTest.lap
    (Compensated.test ε s.cut.H (blur (star r i) h (flat z).1)) z.2.2)
  have e : Measurable (fun z : Domain => blur (star r i) h (flat z).1) :=
    ((blur_smooth s.lip p).continuous.comp flat.continuous.fst).measurable
  have w' : Measurable (fun z : Domain => w ε ‖z.2.2‖) :=
    (measurable_const.add (proj.continuous.norm.measurable.pow_const 2)).inv
  have c := s.cut.regular.continuous.measurable.comp proj.continuous.norm.measurable
  simp_rw [lap_test]
  exact measurable_const.mul (w'.mul ((c.mul w').mul
    ((continuous_fst.inner continuous_snd).measurable.comp (proj.continuous.measurable.prodMk e))))

theorem measurable_action (ε : ℝ) (p : 0 < h) (K : Set Space) :
    AEStronglyMeasurable (action (planar r i) (diffusive (angle i)) (lift s ε h))
      (region T K) := by
  have n : Measurable (fun z : Domain => α/‖z.2.2‖^3) :=
    measurable_const.div (proj.continuous.norm.measurable.pow_const 3)
  apply ((measurable_stream (planar_measurable r i) (lift s ε h)).add
    (n.mul (measurable_lap s ε p))).aestronglyMeasurable.congr
  filter_upwards [ae_momentum T K] with z u
  simp only [Pi.add_apply,Pi.mul_apply,action,diffusive,s.rate _ (norm_pos_iff.mpr u)]

end Wedge.Remove
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
