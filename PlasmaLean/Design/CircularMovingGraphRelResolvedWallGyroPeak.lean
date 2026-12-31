/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallGyroJet
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingItoMaximal
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallShiftLaw

/-! # An angular variance bound on excursions over a complete history -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Interval
namespace WallDiffusion.Gyro
open Gross.Tree.Kinetic
open Gross Gross.Tree Transition
open Orbit Orbit.Magnetic
open Rel.Mild.Column.Change Rel.Mild.Column.Change.Harmonic
open Rel.Collision (H H_pos H_sq H_lipschitz timelike)

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {Q : Measure Book}
    {m r α M P d a L : ℝ} {p n b x : Space} {χ : Space → ℝ} {F : Space → Space}
    {z : Kinetic.State}

open Bath.Burn.Retain

variable {G A : Set Book} {u : Jet Kinetic.State} {C B t : ℝ}

/-- The corrected process relative to its initial observation. -/
def centered (u : Jet Kinetic.State) (t : I) (z : Book) :=
  realCorrected u t z - realCorrected u clockZero z

theorem centered_law (h : Martingale (realCorrected u) available Q)
    [IsFiniteMeasure Q] : Martingale (centered u) available Q := by
  let : OrderBot I := { bot := clockZero, bot_le := fun x => x.property.1 }
  exact h.sub (martingale_const_fun available Q (h.stronglyAdapted ⊥) (h.integrable ⊥))

theorem maximal (q : Kinetic.Covariant D y i Q) (h : u ∈ tests y i)
    (g : ∀ t : I, MeasurableSet[available t] G) (p : 0 < t)
    (e : ∀ᵐ z ∂Q.restrict G, z ∈ A → ∃ a, t < |centered u a z|) :
    (Q.restrict G).real A * t ^ 2 ≤ ∫ z in G, jump u z ^ 2 ∂Q := by
  have := q.finite
  obtain ⟨k, v⟩ := q.equation _ h
  have j := Process.fixed_law (centered_law k) g
  have l (a : I) : MemLp (centered u a) 2 (Q.restrict G) :=
    ((q.second u h a).sub (q.second u h clockZero)).mono_measure Measure.restrict_le_self
  have c : ∀ᵐ z ∂Q.restrict G, Continuous fun a => centered u a z := by
    filter_upwards [ae_restrict_of_ae v] with z w
    exact w.2.sub continuous_const
  let r : ℝ≥0 := ⟨t, p.le⟩
  have t₀ : 0 < r := p
  have b := maximal_bound j l c t₀
  have v : Q.restrict G A ≤ Q.restrict G {z | ∃ a, t < ‖centered u a z‖} := by
    apply measure_mono_ae
    filter_upwards [e] with z s p
    exact (s p).imp fun _ r => by simpa only [Real.norm_eq_abs] using r
  have e₀ : ((r ^ 2 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by positivity
  have f := (ENNReal.le_div_iff_mul_le (.inl e₀) (.inl ENNReal.coe_ne_top)).mp (v.trans b)
  have a := ENNReal.toReal_mono ENNReal.ofReal_ne_top f
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_pow,
    ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)] at a
  exact a

end WallDiffusion.Gyro
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
