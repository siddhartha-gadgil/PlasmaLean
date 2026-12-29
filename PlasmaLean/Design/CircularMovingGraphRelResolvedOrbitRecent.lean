/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitBothMarks
public import PlasmaLean.Design.CircularMovingGraphRelResolvedContactLayer

/-! # Contact over a short interval forces recent residence or a nearby entry -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Classical Interval
namespace Orbit
open Gross.Tree.Kinetic
open Bath.Burn.Retain


variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {R : Measure Book}
variable {a b t r ℓ : ℝ} {B : Space → Space} {k : Collar B}

variable {P Δ : ℝ} {U : Set Space}

variable {V : ℝ}

/-- A local bound using only the momentum support on a collar. -/
def Speed (i : Fin 4) (P V : ℝ) : Prop :=
  ∀ p : Space, ‖p‖ ≤ P → ‖SI.speed i p‖ ≤ V

theorem Speed.light (i : Fin 4) (P : ℝ) : Speed i P SI.light :=
  fun p _ => SI.speed_le _ p

def Collar.band (k : Collar B) (ℓ : ℝ) (i : Fin 4) (P V Δ : ℝ) :=
  Dilation.back ℓ ⁻¹' k.strip (k.width ℓ (Collar.coupling i) P V Δ)

theorem Collar.band_meas (k : Collar B) (ℓ : ℝ) (i : Fin 4) (P V Δ : ℝ) :
    MeasurableSet (k.band ℓ i P V Δ) :=
  (k.strip_measurable _).preimage
    (show Continuous (Dilation.back ℓ) by unfold Dilation.back; fun_prop).measurable

/-- All contacts within the recorded lifetime, including those of a
particle created after the start of the pulse. -/
def reaching (U : Set Space) (ℓ : ℝ) :=
  {z : Book | ∃ t ∈ Icc (z first).1 (z last).1, trace ℓ z t ∈ U}

theorem Free.recent (h : Free y i z) (f : Aligned k y ℓ) (l : 0 < ℓ)
    (m : Cap k ℓ z P) (s : Speed i P V)
    (n : k.width ℓ (Collar.coupling i) P V Δ < k.δ)
    (h₁ : (z first).1 ≤ a) (h₂ : b ≤ (z last).1)
    (t : b - a ≤ Δ) (u : k.Zero (trace ℓ z b)) :
    MapsTo (particlePosition z) (Icc a b) (k.band ℓ i P V Δ) := by
  have g := h.flight f l m (Icc_subset_Icc h₁ h₂)
  have e : k.Flight ℓ (Collar.coupling i) P V (trace ℓ z) (particleMomentum z)
      (particleVelocity i z) a b := {g with velocity := fun _ j r => s _ (g.momentum _ j r)}
  exact fun _ j => e.contact t n u j

open Grazing

theorem Free.residence (h : Free y i z) (f : Aligned k y ℓ) (l : 0 < ℓ)
    (m : Cap k ℓ z P) (s : Speed i P V)
    (n : k.width ℓ (Collar.coupling i) P V Δ < k.δ)
    (c : U ⊆ k.sheet) (j : z ∈ reaching U ℓ) :
    particlePosition z (z first).1 ∈ k.band ℓ i P V Δ ∨
      ENNReal.ofReal Δ ≤ dwell (k.band ℓ i P V Δ) z := by
  obtain ⟨t,q,b⟩ := j
  by_cases p : t - (z first).1 ≤ Δ
  · exact Or.inl (h.recent f l m s n le_rfl q.2 p (c b) (left_mem_Icc.mpr q.1))
  right
  have a : (z first).1 ≤ t-Δ := by linarith only [p]
  have r := h.recent f l m s n a q.2 (by linarith only) (c b)
  have o : Ioc (t-Δ) t ⊆ Icc (z first).1 (z last).1 :=
    Ioc_subset_Icc_self.trans (Icc_subset_Icc a q.2)
  refine le_trans ?_ (lintegral_mono_set (subset_inter o (o.trans h.limits))
    (f:=fun w => Grazing.visits (k.band ℓ i P V Δ) (travel z w)))
  rw [show ENNReal.ofReal Δ = ∫⁻ _ in Ioc (t-Δ) t, (1:ℝ≥0∞) by simp [Real.volume_Ioc] ]
  apply setLIntegral_mono' measurableSet_Ioc
  intro w hw
  rw [Grazing.visits,← particlePosition,ite_eq_left (r (Ioc_subset_Icc_self hw))]

end Orbit
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
