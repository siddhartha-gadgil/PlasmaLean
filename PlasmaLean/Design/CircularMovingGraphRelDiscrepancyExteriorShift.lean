/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyExteriorField
public import PlasmaLean.Design.CircularMovingGraphRelCapTraceParticle

/-! # Centered cone distances -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Exterior
open Pulse.Exterior
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

open RelJump
variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {D H : Flight.Field}
    {x₀ : Total} {f : ℝ → Total}
    {φ χ : Weight}

variable {Y : Pulse.Exterior.Profile} {t : ℝ}

variable {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {u₀ : MaxwellGroup.State}
  {u : History T} {L K C α : ℝ} {ψ : ℝ × Space → ℝ}
variable {V : ℝ → Cell} {ε τ J B : ℝ} {F : Space → Space}

open GraphMetric.PlanarCap
def phaseDistance (b c : Space) (d : ℝ) (U : Total) (Y : Pulse.Exterior.Profile) (t : ℝ) :=
  ∫ z in ball c d ×ˢ univ, ‖U (GraphMetric.PlanarCap.shifted b z) - value Y t z.2‖^2 ∂ν

def stateDistance (b c : Space) (d : ℝ) (k : MaxwellGroup.Kernel) (U U₀ : MaxwellGroup.State) :=
  ∫ x in ball c d, ‖k.observe U (b+x) - k.observe U₀ (b+x)‖^2

theorem phaseDistance_eq (b c : Space) (d : ℝ) (U : Total) (Y : Pulse.Exterior.Profile) (t : ℝ) :
    phaseDistance b c d U Y t =
       ∫ z in ball (b+c) d ×ˢ univ, ‖U z - value Y t z.2‖^2 ∂ν := by
  have e : MeasurableEmbedding (GraphMetric.PlanarCap.shifted b) :=
    (MeasurableEquiv.addLeft b).measurableEmbedding.prodMap MeasurableEmbedding.id
  unfold phaseDistance
  symm
  rw [← integral_indicator (measurableSet_ball.prod MeasurableSet.univ),
    ← integral_indicator (measurableSet_ball.prod MeasurableSet.univ),
    ← (shift_mp b).integral_comp e]
  apply integral_congr_ae
  filter_upwards with z
  simp [GraphMetric.PlanarCap.shifted,indicator,mem_ball]

theorem stateDistance_eq (b c : Space) (d : ℝ) (k : MaxwellGroup.Kernel)
    (U U₀ : MaxwellGroup.State) :
    stateDistance b c d k U U₀ = ∫ x in ball (b+c) d, ‖k.observe (U-U₀) x‖^2 := by
  unfold stateDistance
  symm
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
    ← (measurePreserving_add_left volume b).integral_comp
      (MeasurableEquiv.addLeft b).measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with z
  simp [electric_sub,indicator,mem_ball]

theorem phaseDistance_mono {w : Total} {V : Cell} (b c : Space) {d J t : ℝ}
    (a : MemLp (⇑w) 2 ν) (m : MemLp (⇑V) 2 Species.μ)
    (v : ⇑V =ᵐ[Species.μ] value Y t) (le : d ≤ J) :
    phaseDistance b c d w Y t ≤
      ∫ z in ball (b+c) J ×ˢ univ, ‖w z - value Y t z.2‖^2 ∂ν := by
  have j := phase_eq (b+c) J t a m v
  rw [phaseDistance_eq,← (phase_eq (b+c) d t a m v).2,← j.2]
  exact setIntegral_mono_set j.1 (ae_of_all _ fun _ => dist_pos ..)
    (ae_of_all _ fun _ h => ball_subset_ball le h)

theorem local_le {d J : ℝ} (c : Space) (U : MaxwellGroup.State) (le : d ≤ J) :
    ‖localization c d U‖^2 ≤ ‖localization c J U‖^2 := by
  have i := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable U)).mp (Lp.memLp U)
  rw [local_norm,local_norm,ballEnergy,ballEnergy]
  exact setIntegral_mono_set i.integrableOn (ae_of_all _ fun _ => sq_nonneg _)
    (ae_of_all _ fun _ h => ball_subset_ball le h)

theorem moved_distance (b c : Space) (d : ℝ) (U U₀ : MaxwellGroup.State) :
    ‖localization c d (MaxwellGroup.Kernel.moved (-b) U - MaxwellGroup.Kernel.moved (-b) U₀)‖^2 =
      ‖localization (b+c) d (U-U₀)‖^2 := by
  rw [local_norm,local_norm,ballEnergy,ballEnergy]
  symm
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
    ← (measurePreserving_add_left volume b).integral_comp
      (MeasurableEquiv.addLeft b).measurableEmbedding]
  apply integral_congr_ae
  filter_upwards [(measurePreserving_add_left volume b).quasiMeasurePreserving.ae
      (Lp.coeFn_sub U U₀),Lp.coeFn_sub (MaxwellGroup.Kernel.moved (-b) U)
      (MaxwellGroup.Kernel.moved (-b) U₀), MaxwellGroup.Kernel.moved_ae (-b) U,
      MaxwellGroup.Kernel.moved_ae (-b) U₀] with z j l a h
  simp only [indicator,mem_ball,dist_add_left]
  rw [j,l,Pi.sub_apply,Pi.sub_apply,a,h,sub_neg_eq_add,add_comm z b]
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Exterior
