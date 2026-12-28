/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyMaxwellMoments
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyReaction

/-! # Evaluation of signed moments against light probes -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Maxwell

variable {t R L : ℝ} {a : Space} {D : Set Space}
    {X Y J G : Spacetime → Space} {ρ : Spacetime → ℝ}
    {A B U V : Space → Space} {φ : ℝ × Space → ℝ} {k : Space → ℝ}

variable {m q : Fin 6 → ℝ} {F : Fin 6 → XP → ℝ}
    {p : Retarded.Profile} {b : Symbol}

def readout (u : Spacetime → ℝ) (d : Spacetime → Covector) (ρ : Spacetime → ℝ)
    (J : Spacetime → Space) (x : Spacetime) := u x * ρ x + d x (J x)

theorem readout_eq (f : FinitePhase t L D F) (pm : ∀ i, 0 < m i)
    (q : Fin 6 → ℝ) (u : Spacetime → ℝ) (d : Spacetime → Covector) :
    ∀ᵐ x ∂tube t D,
      readout u d (densityOf q L F) (currentOf m q L F) x =
      ∑ i, ∫ v in closedBall (0:Space) L, F i (x,v) *
        (u x * q i + d x (chargeFlow m q i v)) := by
  filter_upwards [ae_all_iff.mpr fun i => (f i).prod_right_ae,
    ae_all_iff.mpr fun i => (momentum_int f pm q i).prod_right_ae] with x j p
  unfold readout densityOf currentOf
  rw [Finset.mul_sum,map_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have l := ((j i).mul_const (q i)).const_mul (u x)
  have n := (d x).integrable_comp (p i)
  erw [← integral_const_mul,← (d x).integral_comp_comm (p i),← integral_add l n]
  apply setIntegral_congr_fun measurableSet_closedBall
  intro v _
  change u x * (F i (x,v) * q i) + d x (F i (x,v) • chargeFlow m q i v) = _
  rw [map_smul,smul_eq_mul]
  ring

end Maxwell

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
