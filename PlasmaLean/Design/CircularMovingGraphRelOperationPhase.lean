/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelOperationScale

/-! # Identification of thermal phase measures on every untouched slice -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Operation

open Fields MeasureTheory Set Filter Topology Metric
open Flight Flight.Species Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Planar.Kinetic GraphMetric.Cuts
open scoped NNReal ENNReal RealInnerProductSpace ContDiff

open Column Rel.Kernel

variable {W : Set Space} {s : SI.System W} {u : ℝ → Space → Cell} {P : Parameters}
  {b : Calibrated} {a : Preparation} {c N t : ℝ} {x : Space} {z : Zone a c N}

/-- The SI system's restricted phase measure is the entire physical measure. -/
theorem phase (d : Spatial.Thermal s b P u) (i : Fin 4) (t : ℝ) (x : Space) :
    SI.phase (s.u i) t x =
      volume.withDensity (fun p => ENNReal.ofReal
        (10^20 * restore u t x (i.castSucc.castSucc,p))) := by
  rw [SI.phase,PhaseMoment.cap,← withDensity_indicator measurableSet_ball]
  apply withDensity_congr_ae
  filter_upwards [d.density i t x] with p h
  rw [restore,h]
  by_cases hp : p ∈ ball (0:Space) (s.u i).R <;> simp [hp]

theorem population (z : Zone a c N) (h : t ∈ Icc (0:ℝ) 10) (i : Fin 4) :
    speciesLaw z i.castSucc.castSucc t = SI.population z h i := by
  fin_cases i
  · rfl
  · rfl
  · exact z.electronFlow_eq h
  · rfl

theorem finite (z : Zone a c N) (h : t ∈ Icc (0:ℝ) 10) (i : Fin 4) :
    IsFiniteMeasure (speciesLaw z i.castSucc.castSucc t) := by
  rw [population z h]
  fin_cases i
  · exact (z.fuel_rotation h).1.finite
  · exact (z.fuel_rotation h).2.finite
  · exact (z.profile_rotation h).2.finite
  · exact (z.profile_rotation h).1.finite

theorem fixed (d : Spatial.Thermal s b P u) (h : t ∈ Icc (0:ℝ) 10)
    (e : restore u t x = (inventory z).cell t) : s.Fixed z h x := by
  intro i
  let j := i.castSucc.castSucc
  have := finite z h i
  have m : Measurable (fun p => ENNReal.ofReal ((inventory z j).f t p)) :=
    (inventory z j).smooth_at t |>.continuous.measurable.ennreal_ofReal
  rw [phase d,e,← population z h i,← (inventory z j).law h,
    Kernel.Local.populationLaw,← withDensity_smul _ m]
  apply withDensity_congr_ae
  filter_upwards [(inventory z).slot t j] with p hp
  change ENNReal.ofReal (10^20 * (inventory z).cell t (j,p)) =
    ENNReal.ofReal (10^20*N) * ENNReal.ofReal ((inventory z j).f t p)
  rw [hp,← mul_assoc,ENNReal.ofReal_mul (mul_nonneg (by norm_num) (density_nonneg z))]

theorem vacant (d : Spatial.Thermal s b P u) (e : restore u t x = 0) : s.Vacant t x := by
  intro i
  rw [phase d,e]
  refine Eq.trans (withDensity_congr_ae (g:=0) ?_) withDensity_zero
  filter_upwards [species_ae (Lp.coeFn_zero ℝ 1 Species.μ) i.castSucc.castSucc] with p hp
  rw [hp]
  simp

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Operation
