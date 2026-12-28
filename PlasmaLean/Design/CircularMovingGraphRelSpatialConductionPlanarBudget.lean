/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSelect

/-! # From endpoint entropy and the signed law to weighted strong convergence -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

variable (r : Realization T e M P D Z L d par angle H l r₀)
    {f : Space → ℝ} {α ε : ℝ}

def mass (R : ℝ) : ℝ := volume.real (ball (0:Space) R) * 8 * (exp 1 * exp 1)

theorem weight_total (ph : 0 < h) (small : 4*h ≤ T) (R : ℝ) (i : Fin 6) :
    (∫ y, weight h (Front.velocity i y.2) y.1 ∂Front.region T R) ≤ mass R * h := by
  have : SFinite (Planar.slab T) := by unfold Planar.slab; infer_instance
  have j := weight_phase ph T R i
  unfold Front.region at j ⊢
  rw [integral_prod_symm _ j]
  simp only [weight_mass ph small, setIntegral_const,smul_eq_mul]
  let S := Icc (-(4*h)) (4*h)
  have finite : volume S < ⊤ := isCompact_Icc.measure_lt_top
  have cost := (integrableOn_const (C := exp 1*exp 1) finite.ne).integrable_indicator
    measurableSet_Icc
  apply (mul_le_mul_of_nonneg_left
    (integral_mono_of_nonneg (ae_of_all _ (fun x => nonneg h (0,x))) cost ?_)
    measureReal_nonneg).trans
  · rw [integral_indicator_const _ measurableSet_Icc,smul_eq_mul,Real.volume_real_Icc,
      max_eq_left (by linarith),mass]
    exact le_of_eq (by ring)
  filter_upwards with x
  by_cases m : x ∈ S
  · rw [indicator_of_mem m]
    exact upper h (0,x)
  rw [indicator_of_notMem m]
  exact le_of_not_gt (fun a => m (abs_le.mp
    (support ph (show (0,x).1 ≥ (0:ℝ) by exact le_rfl) a.ne').2.1.le))

/-- The third term is signed but the sum controls an absolute error. -/
def budget (i : Fin 6) (f : Space → ℝ) (h ε : ℝ) (y : RayPoint) :=
  8*h * (weightedExcess r i h y + (3*ε) * weight h (Front.velocity i y.2) y.1) +
    bias r i f h y

theorem dominated {y : RayPoint} (ph : 0 < h) (pe : 0 < ε) (hz : 8*h ≤ Z) (py : 0 ≤ y.1.1)
    (lab : ∀ p, |f p| ≤ 1 ∧ gap l r₀ i p ≤ f p * (r₀.val (i,p) - l.val (i,p)) + 3*ε) :
    weight h (Front.velocity i y.2) y.1 *
      (|offset (Front.velocity i y.2) y.1| *
        |phaseOf (speciesPhase r i) y - prior l r₀ Z i y|) ≤ budget r i f h ε y := by
  by_cases w : weight h (Front.velocity i y.2) y.1 = 0
  · simp [budget,weightedExcess,bias,translated,transported,w]
  have o := offset_limit ph py (speed i y.2) w
  have eq : prior l r₀ Z i y =
      if offset (Front.velocity i y.2) y.1 < 0 then l.val (i,y.2) else r₀.val (i,y.2) := by
    simp [prior,Translate.seedProfile,o.trans hz]
  have q := select (g:=phaseOf (speciesPhase r i) y) (lab y.2).1 (lab y.2).2 o pe
  rw [← eq] at q
  refine (mul_le_mul_of_nonneg_left q (positive ph py (speed i y.2))).trans ?_
  apply le_of_eq
  simp only [budget,weightedExcess,excess,gap,bias,Pi.sub_apply,translated,transported,
    phaseOf,speciesPhase,Change.slice,Function.uncurry,Prod.mk.eta]
  ring

theorem budget_total (a : Launch l L) (b : Launch r₀ L)
    (rate : ∀ s, 0 < s → angle i s = α/s^3) (pa : 0 ≤ α)
    (pu : 0 < U) (wide : 2*U < R) (reach : L < U) (pe : 0 < ε) :
    ∃ f : Space → ℝ, ∃ K : ℝ, 0 ≤ K ∧
      (∀ p, |f p| ≤ 1 ∧ gap l r₀ i p ≤ f p * (r₀.val (i,p) - l.val (i,p)) + 3*ε) ∧
      ∀ h : ℝ, 0 < h → 4*h ≤ T → 8*h ≤ Z →
        Integrable (budget r i f h ε) (Front.region T R) ∧
        (∫ y, budget r i f h ε y ∂Front.region T R) ≤
          24 * mass R * ε * h^2 + K*h^3 := by
  obtain ⟨f,c,k,lab⟩ := label a b i pe
  obtain ⟨A,pA,u⟩ := weighted_excess r a b rate pa pu wide reach
  obtain ⟨B,pB,v⟩ := weak_moment r a b (by linarith : L < R) i c k
  refine ⟨f,8*A+B,by positivity,lab,?_⟩
  intro h ph ht hz
  obtain ⟨ix,x⟩ := u h ph ht (by linarith)
  obtain ⟨iy,y⟩ := v h ph ht
  have iz := weight_phase ph T R i
  have z := weight_total ph ht R i
  have m := iz.const_mul (3*ε)
  refine ⟨((ix.add m).const_mul _).add iy,?_⟩
  unfold budget
  erw [integral_add ((ix.add m).const_mul (8*h)) iy,integral_const_mul,
    integral_add ix m,integral_const_mul]
  have w := (le_abs_self _).trans y
  linear_combination 8*h * x + 24*h*ε * z + w

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
