/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTailPolarDoubled
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyUniformDuring

/-! # Capped representatives for the six high momentum marginals -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded.Tail
open Fields MeasureTheory Set Filter Topology Metric Planar Column Sheet MaxwellGroup.Kirchhoff Lateral
open MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

open Discrepancy.Uniform Discrepancy.Comparison Rel.Kernel.Local.Reaction
variable {X : Fin 6 → Spacetime → Space → ℝ} {T A B L : ℝ}

def boundAt (L B : ℝ) := volume.real (closedBall (0:Space) L) * B
def portion (L A : ℝ) (X : Fin 6 → Spacetime → Space → ℝ) (i : Fin 6) :=
  high L A (Function.uncurry (X i))
def cut (L A B : ℝ) (X : Fin 6 → Spacetime → Space → ℝ) (i : Fin 6) (z : Space × ℝ) :=
  min (boundAt L B) (portion L A X i z)
def aggregate (L A B : ℝ) (X : Fin 6 → Spacetime → Space → ℝ) (z : Space × ℝ) :=
  ∑ i, cut L A B X i z

theorem cut_bound (p : 0 ≤ B) (i : Fin 6) (z : Space × ℝ) :
    cut L A B X i z ∈ Icc 0 (boundAt L B) :=
  ⟨le_min (mul_nonneg measureReal_nonneg p) (integral_nonneg fun _ => abs_nonneg _),
    min_le_left _ _⟩

theorem cut_meas {i : Fin 6} (m : Measurable (Function.uncurry (X i))) :
    Measurable (cut L A B X i) :=
  measurable_const.min (high_meas m)

theorem cut_eq {i : Fin 6} (p : 0 ≤ B) {z : Space × ℝ}
    (h : ∀ᵐ y ∂volume.restrict (closedBall (0:Space) L), X i (stamp z) y ∈ Icc 0 B) :
    cut L A B X i z = portion L A X i z := by
  apply min_eq_right
  have k : IntegrableOn (fun _ => B) (closedBall (0:Space) L) :=
    integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne
  have s : volume.restrict (closedBall (0:Space) L \ closedBall 0 A) ≤
      volume.restrict (closedBall 0 L) := Measure.restrict_mono sdiff_subset le_rfl
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (Integrable.mono_measure k s)
    (Eventually.mono (ae_mono s h) fun _ a => (abs_of_nonneg a.1).trans_le a.2)).trans ?_
  exact (integral_mono_measure s (ae_of_all _ fun _ => p) k).trans_eq (setIntegral_const _)

theorem mass_portion {f : Total} {x b : Space} {t : ℝ}
    (i : Integrable (fun y => f (x+b,y)) Species.μ)
    (cap : ∀ᵐ y ∂Species.μ, y.2 ∉ closedBall 0 L → f (x+b,y) = 0)
    (rep : ∀ j, ∀ᵐ p : Space, f (x+b,j,p) = X j (stamp (x,t)) p) :
    mass A f (x+b) = ∑ j, portion L A X j (x,t) := by
  have e : (allSlots A)ᶜ = (univ : Set (Fin 6)) ×ˢ (closedBall (0:Space) A)ᶜ := by
    ext; simp [allSlots]
  have l := i.abs.integrableOn (s:=(allSlots A)ᶜ)
  rw [IntegrableOn,e,← Measure.prod_restrict,Measure.restrict_univ] at l
  rw [mass,e,← Measure.prod_restrict,Measure.restrict_univ,integral_prod _ l,integral_count]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold portion high
  rw [← integral_indicator (measurableSet_closedBall.diff measurableSet_closedBall),
    ← integral_indicator measurableSet_closedBall.compl]
  apply integral_congr_ae
  filter_upwards [rep j,Measure.ae_count_iff.mp (Measure.ae_ae_of_ae_prod cap) j] with y hy cy
  by_cases h : y ∈ closedBall (0:Space) L
  · simp [indicator,h,hy]
  simp [indicator,h,cy h]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded.Tail
