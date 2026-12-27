/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphFlightWeight
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Maxwellian measures in physical velocity coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Flights
open Set Filter Topology Fields MeasureTheory Liouville Lorentz Metric
open scoped ENNReal

/-- Velocity measure for particle number and squared-speed weighted energy,
before division by the corresponding full Maxwellian moment. -/
def velocityLaw (β : ℝ) (en : Bool) : Measure Space :=
  volume.withDensity (fun v => Liouville.weight β en (‖v‖^2))

/-- Factor the Liouville launch law exactly on spatial and velocity rectangles. -/
theorem velocity_rectangle (β : ℝ) (en : Bool) {U V : Set Space}
    (mu : MeasurableSet U) (mv : MeasurableSet V) :
    ensemble (Liouville.weight β en)
      (position ⁻¹' ((WithLp.toLp 2) ⁻¹' U) ∩ velocity ⁻¹' ((WithLp.toLp 2) ⁻¹' V)) =
      volume U * velocityLaw β en V := by
  let F := fun y : Phase => ((WithLp.toLp 2 (position y) : Space), (WithLp.toLp 2 (velocity y) : Space))
  have mp : MeasurePreserving F volume (volume.prod volume) :=
    ((PiLp.volume_preserving_toLp (Fin 3)).prod (PiLp.volume_preserving_toLp (Fin 3))).comp volume_split
  let f := fun y : Space × Space => Liouville.weight β en (‖y.2‖^2)
  have mf : Measurable f := (measurable_weight β en).comp (by fun_prop)
  have eq : Liouville.weight β en ∘ speedSq = f ∘ F := by
    funext y
    simp only [Function.comp_apply,f,F,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
    simp [velocity,speedSq,pow_two]
  change ensemble _ (F ⁻¹' (U ×ˢ V)) = _
  rw [ensemble,eq,withDensity_apply _ (mp.measurable (mu.prod mv))]
  have map := lintegral_map mf (mp.restrict_preimage (mu.prod mv)).measurable
    (μ := volume.restrict (F ⁻¹' (U ×ˢ V)))
  rw [(mp.restrict_preimage (mu.prod mv)).map_eq] at map
  refine map.symm.trans ?_
  rw [setLIntegral_prod f mf.aemeasurable]
  rw [velocityLaw,withDensity_apply _ mv,mul_comm]
  exact setLIntegral_const (μ := volume) U (∫⁻ y in V, Liouville.weight β en (‖y‖^2))

/-- Both full velocity moments are finite and strictly positive. -/
theorem velocity_total {β : ℝ} (pb : 0 < β) (en : Bool) :
    velocityLaw β en univ ≠ ⊤ ∧ 0 < (velocityLaw β en).real univ := by
  let U := ball (0 : Space) 1
  let e : Vec3 ≃L[ℝ] Space := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  have op : IsOpen U := isOpen_ball
  have ne : U.Nonempty := ⟨0,mem_ball_self one_pos⟩
  have cp := e.toHomeomorph.isCompact_preimage.mpr (isBounded_ball (x := (0 : Space)) (r := 1)).isCompact_closure
  have fin : volume (e ⁻¹' U) ≠ ⊤ :=
    ne_top_of_le_ne_top cp.measure_lt_top.ne (measure_mono (preimage_mono subset_closure))
  have ou := op.preimage e.continuous
  have hi := finite_launch pb en ou.measurableSet fin
  have lo := positive_launch ou (ne.preimage e.surjective) β en
  have eq := velocity_rectangle β en op.measurableSet MeasurableSet.univ
  simp only [preimage_univ,inter_univ] at eq
  have h : velocityLaw β en univ ≠ ⊤ := by
    intro he
    rw [he,ENNReal.mul_top (op.measure_pos volume ne).ne'] at eq
    exact hi eq
  refine ⟨h,ENNReal.toReal_pos ?_ h⟩
  intro he
  rw [he,mul_zero] at eq
  exact lo eq

/-- A single cutoff controls both velocity tails independently of position. -/
theorem velocity_tail {β δ : ℝ} (pb : 0 < β) (pd : 0 < δ) :
    ∃ V : ℝ, 0 < V ∧ ∀ en : Bool,
      (velocityLaw β en).real {v | V < ‖v‖} < δ * (velocityLaw β en).real univ := by
  let F := fun n : ℕ => {v : Space | (n:ℝ) < ‖v‖}
  have empty : (⋂ n, F n) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨n,hn⟩ := exists_nat_gt ‖x‖
    exact hn.not_ge (le_of_lt (mem_iInter.mp hx n))
  have small : ∀ᶠ n in atTop, ∀ en : Bool,
      (velocityLaw β en).real (F n) < δ * (velocityLaw β en).real univ := by
    rw [eventually_all]
    intro en
    obtain ⟨fin,pos⟩ := velocity_total pb en
    have lim := tendsto_measure_iInter_atTop (μ := velocityLaw β en) (s := F)
      (fun _ => (isOpen_lt continuous_const continuous_norm).measurableSet.nullMeasurableSet)
      (fun m n h x hx => lt_of_le_of_lt (show (m:ℝ) ≤ n from Nat.cast_le.mpr h) (show (n:ℝ) < ‖x‖ from hx))
      ⟨0,ne_top_of_le_ne_top fin (measure_mono (subset_univ _))⟩
    rw [empty,measure_empty] at lim
    have lr := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim
    rw [ENNReal.toReal_zero] at lr
    exact lr.eventually (gt_mem_nhds (mul_pos pd pos))
  obtain ⟨n,hn,h⟩ := ((eventually_gt_atTop 0).and small).exists
  exact ⟨n,Nat.cast_pos.mpr hn,h⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Flights
