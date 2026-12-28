/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStressObstructionAeLoss

/-! # A shrinking sequence of uniform detectors at a fixed patch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

open Rel.Kernel Rel.Kernel.Local.Reaction Spatial
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

namespace StressObstruction

variable {D O U W : Set Space} {z X : Space} {M h δ : ℝ} {g : Space → ℝ}

variable {ρ S : ℝ → Space → ℝ} {J : ℝ → Space → Space}

/-- On the normalized support the rescaled signal is uniformly
bounded independently of the scale and time. -/
theorem normal_bound (o : IsOpen W) (b : Balance W 10 M ρ S J)
    (s : tsupport g ⊆ ball (0:Space) 1) (p : 0 < h) (q : ball z h ⊆ W)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 10) :
    Measurable (fun y => J t (z+h • y)) ∧
      ∀ᵐ y ∂volume, y ∈ tsupport g → ‖J t (z+h • y)‖ ≤ M := by
  have m : Measurable (J t) := b.current.comp (measurable_const.prodMk measurable_id)
  refine ⟨m.comp (by fun_prop),?_⟩
  filter_upwards [(blow_up z p).1.ae ((ae_restrict_iff' o.measurableSet).mp
    (b.flux t ht))] with y j a
  apply j
  apply q
  rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg p.le]
  exact mul_lt_of_lt_one_right p (mem_ball_zero_iff.mp (s a))

/-- Any uniform positive lower bound that survives the blow-up
forces the corresponding time property to be null. -/
theorem no_uniform_signal {P : ℝ → Prop} {d : ℝ} (pd : 0 < d)
    (o : IsOpen W) (u : z ∈ W) (b : Balance W 10 M ρ S J)
    (c : ContDiff ℝ ∞ g) (k : HasCompactSupport g)
    (s : tsupport g ⊆ ball (0:Space) 1) (n : ∀ x, 0 ≤ g x)
    (l : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t ∈ Icc (0:ℝ) 10, P t →
      d ≤ ∫ y, fderiv ℝ g y (J t (z+h • y))) :
    ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) 10), ¬ P t := by
  apply time_null (b:=-(∫ x, ‖fderiv ℝ g x‖ * M)) pd
  intro ε pe
  obtain ⟨r,pr,j⟩ := Metric.isOpen_iff.mp o _ u
  have a : Tendsto (fun h : ℝ => 12 * (h * (∫ x, g x) * M)) (𝓝[>] 0) (𝓝 0) := by
    have q : Continuous (fun h : ℝ => 12 * (h * (∫ x, g x) * M)) := by fun_prop
    simpa using (q.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  obtain ⟨h,p,f,e,v⟩ := ((eventually_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)).and
    ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds pr)).and
      ((a.eventually (gt_mem_nhds pe)).and l))).exists
  have y := (ball_subset_ball f.le).trans j
  obtain ⟨m,i,t⟩ := scaled_cost o b c k s n p y
  refine ⟨_,m,i,?_,v,fun _ ha _ hb lt => (t _ ha _ hb lt).trans e.le⟩
  intro t ht
  obtain ⟨mv,r⟩ := normal_bound o b s p y ht
  have w := (detector_bound c k mv r).2
  rw [Real.norm_eq_abs] at w
  exact (abs_le.mp w).1

end StressObstruction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
