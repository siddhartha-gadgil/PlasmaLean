/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedExitAdvance

/-! # A first outward passage forces at least one unit of positive radial variation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic
namespace Crossing
variable {U : Space} {ρ t l a b : ℝ} {n : ℕ}

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}
    {T : Set ℝ}

/-- An actual outward passage while the particle is alive. A trajectory
already back inside at the end of the interval still contributes. -/
def exits (U : Space) (ρ : ℝ) (T : Set ℝ) : Set Book :=
  {z | ∃ a b : ℝ, a ≤ b ∧ Icc a b ⊆ Icc (z first).1 (z last).1 ∩ T ∧
    particlePosition z a ∈ ball U ρ ∧ particlePosition z b ∉ ball U ρ}

def charge (i : Fin 4) (U : Space) (ρ : ℝ) (n : ℕ) (s : Gross.Tree.Kinetic.State) :=
  ENNReal.ofReal (cost U ρ n s.2.1 (SI.speed i s.2.2))

def score (i : Fin 4) (U : Space) (ρ : ℝ) (T : Set ℝ) (n : ℕ) (z : Book) :=
  ∫⁻ t in Icc (z first).1 (z last).1 ∩ T, charge i U ρ n (travel z t)

theorem charge_meas : Measurable (charge i U ρ n) :=
  ((cost_cont U ρ n).comp (continuous_snd.fst.prodMk
    ((SI.speed_smooth i).continuous.comp continuous_snd.snd))).measurable.ennreal_ofReal

theorem path (p : Gross.Tree.Kinetic.Motion y i z) (j : z ∈ exits U ρ T) :
    ∀ᶠ n : ℕ in atTop, (1:ℝ≥0∞) ≤ score i U ρ T n z := by
  obtain ⟨a,b,o,m,u,v⟩ := j
  have s := m.trans inter_subset_left
  rw [mem_ball,dist_eq_norm] at u v
  have k : 0 ≤ ρ := (norm_nonneg _).trans u.le
  have h := gate_zero (pow_lt_pow_left₀ u (norm_nonneg _) (by norm_num : (2:ℕ) ≠ 0))
  filter_upwards [h] with n hn
  have l := advance U ρ n o (fun t ht => (p.velocity t (s ht)).mono s)
    (p.continuous.mono s)
  rw [hn,gate_one (pow_le_pow_left₀ k (le_of_not_gt v) 2),sub_zero] at l
  have e := ENNReal.ofReal_le_ofReal l
  rw [ENNReal.ofReal_one] at e
  have sub : Ioc a b ⊆ Icc (z first).1 (z last).1 ∩ T := Ioc_subset_Icc_self.trans m
  refine le_trans ?_ (lintegral_mono_set sub (f:=fun t => charge i U ρ n (travel z t)))
  have u : ContinuousOn (particlePosition z) (Icc a b) :=
    fun t j => ((p.velocity t (s j)).mono s).continuousWithinAt
  have c := (cost_cont U ρ n).comp_continuousOn (u.prodMk (p.continuous.mono s))
  have m := ((c.integrableOn_compact (μ:=volume) isCompact_Icc).mono_set Ioc_subset_Icc_self)
  exact e.trans_eq (ofReal_integral_eq_lintegral_ofReal m (ae_of_all _ fun t =>
    cost_nonneg U ρ n (particlePosition z t) (particleVelocity i z t)))

end Crossing

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
