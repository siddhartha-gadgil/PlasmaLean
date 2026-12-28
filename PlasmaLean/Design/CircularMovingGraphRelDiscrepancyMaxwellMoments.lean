/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyWaveInt

/-! # Charge and current of a signed six-species distribution -/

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

def densityOf (q : Fin 6 → ℝ) (L : ℝ) (F : Fin 6 → XP → ℝ) (x : Spacetime) :=
  ∑ i, ∫ p in closedBall (0:Space) L, F i (x,p) * q i

def currentOf (m q : Fin 6 → ℝ) (L : ℝ) (F : Fin 6 → XP → ℝ) (x : Spacetime) :=
  ∑ i, ∫ p in closedBall (0:Space) L, F i (x,p) • (q i • Average.V (m i) p)

def FinitePhase (t L : ℝ) (D : Set Space) (F : Fin 6 → XP → ℝ) :=
  ∀ i, Integrable (F i) (sectionMeasure t D (closedBall 0 L))

theorem density_int (f : FinitePhase t L D F) (q : Fin 6 → ℝ) :
    Integrable (densityOf q L F) (tube t D) :=
  integrable_finsetSum _ fun i _ => ((f i).mul_const (q i)).integral_prod_left

def chargeFlow (m q : Fin 6 → ℝ) (i : Fin 6) (v : Space) := q i • Average.V (m i) v

theorem momentum_int (f : FinitePhase t L D F) (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ) (i : Fin 6) :
    Integrable (fun y => F i y • chargeFlow m q i y.2)
      (sectionMeasure t D (closedBall 0 L)) := by
  have h : Continuous (chargeFlow m q i) :=
    (continuous_const (y:=q i)).smul (Average.V_smooth (pm i)).continuous
  obtain ⟨M,v⟩ := (isCompact_closedBall (0:Space) L).exists_bound_of_continuousOn h.continuousOn
  apply (f i).smul_bdd M (h.comp continuous_snd).aestronglyMeasurable
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (ae_restrict_mem (measurableSet_closedBall (x:=(0:Space)) (ε:=L)))] with y hy
  exact v _ hy

theorem current_int (f : FinitePhase t L D F) (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ) :
    Integrable (currentOf m q L F) (tube t D) :=
  integrable_finsetSum _ fun i _ => (momentum_int f pm q i).integral_prod_left

end Maxwell

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
