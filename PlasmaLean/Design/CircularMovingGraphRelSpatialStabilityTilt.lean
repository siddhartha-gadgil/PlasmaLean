/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySplit

/-! # Isotope perturbations preserving every local charge measurement -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

open Pulse SheetRun
namespace Stability


open Rel.Transfer

variable {v w : Cell} {δ : ℝ} {X Y : Total}

/-- Perturb deuterium and tritium in opposite directions while
keeping all other populations unchanged. -/
def skew (δ : ℝ) : Fin 6 → ℝ := ![δ,-δ,0,0,0,0]

theorem skew_le (p : 0 ≤ δ) (i : Fin 6) : |skew δ i| ≤ δ := by
  fin_cases i <;> simp [skew,abs_of_nonneg p,p]

def Tilt (δ : ℝ) (v w : Cell) :=
  ⇑w =ᵐ[Species.μ] fun y => (1+skew δ y.1)*v y

theorem Tilt.count (t : Tilt δ v w) (i : Fin 6) :
    rawCount w i = (1+skew δ i)*rawCount v i := by
  rw [rawCount,rawCount,← integral_const_mul]
  exact integral_congr_ae (species_ae t i)

theorem Tilt.split (t : Tilt δ v w) (h : Split 0 v) : Split δ w := by
  unfold Split
  rw [t.count,t.count,t.count,h.1,h.2]
  norm_num [skew]
  constructor <;> ring

/-- Charge is a finite sum of the six moments, at each spatial point. -/
theorem charge_eq (e : ℝ) (v : Cell) :
    (∫ y, v y * charges e y.1 ∂Species.μ) = ∑ i, rawCount v i * charges e i := by
  have m : Measurable (fun y : Species.Momentum => charges e y.1) :=
    (measurable_of_finite _).comp measurable_fst
  have i := (L1.integrable_coeFn v).mul_bdd m.aestronglyMeasurable
    (c:=‖charges e‖) (ae_of_all _ fun y => norm_le_pi_norm _ y.1)
  rw [integral_prod _ i,integral_count]
  apply Finset.sum_congr rfl
  intro i _
  change (∫ y, v (i,y) * charges e i) = _
  rw [integral_mul_const,rawCount]

theorem Tilt.charge (t : Tilt δ v w) (h : Split 0 v) (e : ℝ) :
    (∫ y, w y * charges e y.1 ∂Species.μ) = ∫ y, v y * charges e y.1 ∂Species.μ := by
  rw [charge_eq,charge_eq]
  simp only [t.count,Fin.sum_univ_succ]
  norm_num [skew,charges,h.1,h.2]
  ring

/-- This perturbation can be made inside any positive relative radius.
No correction to the electromagnetic launch is involved. -/
theorem tilt (e : ℝ) (p : 0 ≤ δ) (s : ∀ᵐ x, Split 0 (atPoint X x))
    (q : ∀ᵐ x, Species.density (charges e) X x = 0) :
    ∃ Y : Total, Neutral (charges e) δ X Y ∧ ∀ᵐ x, Tilt δ (atPoint X x) (atPoint Y x) := by
  have m : Measurable (fun z : Phase => skew δ z.2.1) :=
    (measurable_of_finite _).comp measurable_snd.fst
  have i : Integrable (fun z => (1+skew δ z.2.1)*X z) ν :=
    (L1.integrable_coeFn X).bdd_mul (measurable_const.add m).aestronglyMeasurable
      (c:=1+δ) (ae_of_all _ fun z => (norm_add_le ..).trans
        (add_le_add (norm_one (α:=ℝ)).le (skew_le p _)))
  let Y := i.toL1 _
  have j : ⇑Y =ᵐ[ν] fun z => (1+skew δ z.2.1)*X z := i.coeFn_toL1
  have a : ∀ᵐ x, Tilt δ (atPoint X x) (atPoint Y x) := by
    filter_upwards [RelFiber.curry_ae ENNReal.one_ne_top X,RelFiber.curry_ae ENNReal.one_ne_top Y,
      Measure.ae_ae_of_ae_prod j] with x k l f
    unfold Tilt atPoint
    filter_upwards [k,l,f] with y k l f
    rw [k,l,f]
  refine ⟨Y,⟨?_,?_⟩,a⟩
  · filter_upwards [j] with z hz
    refine ⟨?_,fun k => absurd (mem_univ z.1) k⟩
    rw [hz,add_mul,one_mul,add_sub_cancel_left,abs_mul]
    exact mul_le_mul_of_nonneg_right (skew_le p _) (abs_nonneg _)
  filter_upwards [RelFiber.curry_ae ENNReal.one_ne_top X,RelFiber.curry_ae ENNReal.one_ne_top Y,
    s,q,a] with x k l f z t
  unfold Species.density at z ⊢
  rw [integral_congr_ae (l.symm.mono fun y h => congrArg (· * charges e y.1) h)]
  change (∫ y, atPoint Y x y * charges e y.1 ∂Species.μ) = _
  rw [t.charge f]
  exact (integral_congr_ae (k.mono fun y h => congrArg (· * charges e y.1) h)).trans z

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
