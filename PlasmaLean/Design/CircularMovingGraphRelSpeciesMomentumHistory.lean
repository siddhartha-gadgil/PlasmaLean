/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpeciesMomentumMild
public import PlasmaLean.Design.CircularMovingGraphRelMildPath
public import TauCeti.Analysis.ODE.Gronwall.Integrable
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothReal

/-! # Momentum bounds for the observed electric field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Flight.Species
open Fields Set MeasureTheory Filter Topology
open scoped ENNReal

open MaxwellGroup


open Metric
open scoped NNReal

open Mild

def MomentumLocal (P T : ℝ) (F : ℝ → Total → Total) : Prop :=
  ∀ s ∈ Icc 0 T, ∀ r ≥ P, ∀ w : Total,
    (∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 r → w z = 0) →
    ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 r → F s w z = 0

variable (m q : Fin 6 → ℝ) (pm : ∀ i, 0 < m i)
  {t ρ T P : ℝ} {F : ℝ → Total → Total} {K : ℝ≥0} {x₀ : Total} {f : ℝ → Total}

/-- A majorant for electric acceleration suffices on the interval of evolution. -/
theorem mild_momentum (D H : Field) {g : ℝ → ℝ} (c : Continuous g) (b : boost q D T g)
    (hr : 0 ≤ ρ) (gain : Gain F K T) (loc : MomentumLocal P T F)
    (off : ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 P → x₀ z = 0)
    (u : Solves (transport m q pm D H 1) ρ F x₀ T f) (ht : t ∈ Icc 0 T) :
    ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 (radius P g t) → f t z = 0 :=
  MomentumCut.mild_tail m q pm D H P c b hr gain
    (fun s hs => MomentumCut.tail_lip 0 _ (gain.lip s hs)
      (loc s hs _ (radius_mono q D P b hs.1 hs.2))) off u ht

variable (k : MaxwellGroup.Kernel) (p : 0 ≤ T) (u : History T)

/-- Exact bounded-continuous electric observation, clamped at the two pulse endpoints. -/
def observedE (s : ℝ) : BoundedContinuousFunction Space Space :=
  readE.compLeftContinuousBounded Space (k.observePath u (projIcc 0 T p s))

theorem observedE_apply (s : ℝ) (x : Space) :
    observedE k p u s x = (E k p u).val s x := rfl

theorem observedE_cont : Continuous (observedE k p u) :=
  (readE.compLeftContinuousBounded Space).continuous.comp
    ((k.observePath u).continuous.comp continuous_projIcc)

/-- Charge supremum times the actual instantaneous electric supremum. -/
def electricRate (s : ℝ) : ℝ := ‖q‖ * ‖observedE k p u s‖

theorem electricRate_cont : Continuous (electricRate q k p u) :=
  continuous_const.mul (observedE_cont k p u).norm

theorem electricRate_boost : boost q (E k p u) T (electricRate q k p u) :=
  fun s _ y => mul_le_mul_of_nonneg_left ((observedE k p u s).norm_coe_le_norm y) (norm_nonneg _)

theorem momentum_history (H : Field) (hr : 0 ≤ ρ) (gain : Gain F K T)
    (loc : MomentumLocal P T F)
    (off : ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 P → x₀ z = 0)
    (sol : Solves (transport m q pm (E k p u) (B k p H u) 1) ρ F x₀ T f)
    (ht : t ∈ Icc 0 T) :
    ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 (P + ∫ s in (0:ℝ)..t, ‖q‖ * ‖observedE k p u s‖) →
      f t z = 0 :=
  mild_momentum m q pm _ _ (electricRate_cont q k p u) (electricRate_boost q k p u)
    hr gain loc off sol ht
