/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarRegularization

/-! # Uniform bounds on currents from both stages of the construction -/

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

open Pulse Pulse.Discrepancy Pulse.Discrepancy.Rays Pulse.Discrepancy.Rays.Maxwell
open Column.Sheet CoilControl MaxwellGroup RelBackground
open Rel.Transfer (Sensors)
open Spatial
variable {τ b c ε P₀ R₀ N Q Λ tol : ℝ} {s : Sensors}
    {w : Device τ b} {x : Zone w.a c 1} {y : Zone w.a c 0.9}
    {W : Set Space} {Ψ : Space ≃ₜ Space} {j : CurvedFace} {q : AnglePoint}


private theorem read_cell (e : ℝ) :
    Continuous (fun u : Cell => readE (Discrepancy.Exterior.cellFlow masses (charges e) u)) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  refine continuous_pi fun i => ?_
  let p := (EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp readE
  let w := fun y => p (Species.weight masses (charges e) y)
  have c : Continuous w := p.continuous.comp (Species.weight_cont _ _ masses_pos)
  have bd (y) : ‖w y‖ ≤ ‖p‖ * ‖charges e‖ :=
    (p.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (Species.weight_norm masses _ masses_pos y) (norm_nonneg _))
  have h := (integralTest_lip c.measurable (show 0 ≤ ‖p‖ * ‖charges e‖ by positivity) bd).continuous
  refine h.congr (fun u => ?_)
  change integralTest w u = p (Discrepancy.Exterior.cellFlow masses (charges e) u)
  rw [Discrepancy.Exterior.cellFlow,← p.integral_comp_comm
    (Discrepancy.Exterior.flow_int masses_pos _ _)]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [w,map_smul,smul_eq_mul]

theorem cell_ceiling {u : Cell} (box : ∀ᵐ y ∂Species.μ, u y ∈ Icc 0 M)
    (off : ∀ᵐ p ∂Species.μ, p.2 ∉ closedBall 0 L → u p = 0) (e : ℝ) :
    ‖Discrepancy.Exterior.cellFlow masses (charges e) u‖ ≤
      CapLocal.ceiling (charges e) M L := by
  let g := (CapLocal.slab L).indicator (fun _ => M * ‖charges e‖)
  have i : Integrable g Species.μ :=
    (integrable_indicator_iff (CapLocal.slab_compact L).measurableSet).mpr
      (integrableOn_const (CapLocal.slab_compact L).measure_lt_top.ne)
  have eq : ∫ y, g y ∂Species.μ = CapLocal.ceiling (charges e) M L := by
    unfold g
    rw [integral_indicator (CapLocal.slab_compact L).measurableSet,setIntegral_const,smul_eq_mul]
    rfl
  rw [← eq,Discrepancy.Exterior.cellFlow]
  apply norm_integral_le_of_norm_le i
  filter_upwards [box,off] with y b a
  by_cases k : y ∈ CapLocal.slab L
  · rw [show g y = _ from indicator_of_mem k (fun _ => M * ‖charges e‖),norm_smul,
      Real.norm_of_nonneg b.1]
    exact mul_le_mul b.2 (Species.weight_norm _ _ masses_pos y) (norm_nonneg _) (b.1.trans b.2)
  rw [show g y = _ from indicator_of_notMem k (fun _ => M * ‖charges e‖),
    a (fun p => k ⟨mem_univ _,p⟩),zero_smul,norm_zero]

/-- A common bound in the normalization of Maxwell's evolution. -/
def densityCap (ε : ℝ) (par : Parameters) (N L : ℝ) :=
  ‖readE‖ * |CapLocal.ceiling (charges (chargeUnit ε)) (par.A+10*N) L|

variable (r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L s angle W C Λ tol)

theorem density_meas : Measurable (Function.uncurry (density r)) :=
  ((read_cell (chargeUnit ε)).comp_stronglyMeasurable r.traces.meas).measurable

theorem density_le (t : ℝ) (z : Space) : ‖density r t z‖ ≤ densityCap ε par N L :=
  (readE.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((cell_ceiling (r.traces.box t z) (r.traces.support t z) _).trans (le_abs_self _))
    (norm_nonneg _))

theorem regularized_le (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 (r.run.run k).time) :
    ∀ᵐ x, ‖kineticCurrent (chargeUnit ε) L ((r.run.run k).f t) x‖ ≤ densityCap ε par N L := by
  have off := r.run.sample.cap k t ht
  have box := ((r.run.run k).pulse.evolution.box t ht).mono
    (add_le_add_right (mul_le_mul_of_nonneg_right (ht.2.trans (r.run.run k).le)
      (r.run.run k).source.safe.growth) _)
  filter_upwards [kinetic_eq off (chargeUnit ε),CapLocal.bounded_moments masses
    (charges (chargeUnit ε)) masses_pos box off] with x hx h
  rw [hx]
  exact (readE.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h.2.trans (le_abs_self _))
    (norm_nonneg _))

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
