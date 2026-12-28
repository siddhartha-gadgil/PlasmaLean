/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelTangentFluxPairs

/-! # Controlling glancing particles by the phase density cap -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval ContDiff
namespace Conduction.Transit.Flux
open Rel.Average Rel.Kernel.Local.Reaction Pulse RelJump

variable {h b R z t T L e a : ℝ} {p x u : Space}


open PlanarResponse.Opening

variable {f : Total} {M C : ℝ}

def cellCap (L M : ℝ) := Species.μ.real (CapLocal.slab L) * M

theorem cellCap_pos (L : ℝ) (pm : 0 ≤ M) : 0 ≤ cellCap L M :=
  mul_nonneg measureReal_nonneg pm

theorem fiber_limit {g : Species.Momentum → ℝ}
    (box : ∀ᵐ y ∂Species.μ, ‖g y‖ ≤ M)
    (off : ∀ᵐ y ∂Species.μ, y.2 ∉ closedBall 0 L → g y = 0) :
    ‖∫ y, g y ∂Species.μ‖ ≤ cellCap L M := by
  let K := CapLocal.slab L
  have k := CapLocal.slab_compact L
  have j : Integrable (K.indicator (fun _ => M)) Species.μ :=
    (integrable_indicator_iff k.measurableSet).mpr (integrableOn_const k.measure_ne_top)
  refine (norm_integral_le_of_norm_le j ?_).trans_eq ?_
  · filter_upwards [box,off] with y h l
    by_cases q : y ∈ K
    · rw [indicator_of_mem q]
      exact h
    rw [indicator_of_notMem q,l (fun a => q ⟨mem_univ _,a⟩),norm_zero]
  rw [integral_indicator k.measurableSet,setIntegral_const,smul_eq_mul]
  rfl

def glance (e L M : ℝ) := cellCap L M * (‖charges e‖*2)

theorem glance_pos (e L : ℝ) (pm : 0 ≤ M) : 0 ≤ glance e L M :=
  mul_nonneg (cellCap_pos _ pm) (by positivity)

theorem comparison (pa : 0 < a) (e : ℝ) (u : Box M f) (off : Supported L f) :
    ∀ᵐ x,
      reading (velocityWeight e a) f x ∈ Icc 0 (|e| * kineticCarriers L f x) ∧
      |kineticCurrent e L f x 1| ≤ reading (velocityWeight e a) f x + glance e L M * a := by
  filter_upwards [signed_ae off e,carriers_ae off,(L1.integrable_coeFn f).prod_right_ae,
    Measure.ae_ae_of_ae_prod u,Measure.ae_ae_of_ae_prod off] with x j k i b o
  rw [k,j]
  let g (y : Species.Momentum) := f (x,y)
  have iv := (velocity_bounded e a).fiber_int i
  have ic := carriers_bounded.fiber_int i
  have pos : ∀ᵐ y ∂Species.μ, 0 ≤ g y := b.mono (fun _ h => h.1)
  have mass := fiber_limit (g:=g)
    (b.mono (fun _ h => by rw [Real.norm_of_nonneg h.1]; exact h.2)) o
  constructor
  · refine ⟨integral_nonneg_of_ae ?_,?_⟩
    · filter_upwards [pos] with y p
      exact mul_nonneg p (gate_interval pa e y.1 y.2).1
    rw [reading,reading,← integral_const_mul]
    apply integral_mono_ae iv (ic.const_mul _)
    filter_upwards [pos] with y p
    change g y * velocityWeight e a y ≤ |e| * (g y * carriersTest y)
    rw [mul_left_comm |e|]
    exact mul_le_mul_of_nonneg_left (gate_interval pa e y.1 y.2).2 p
  let d := ‖charges e‖ * (2*a)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (iv.add (i.mul_const d)) ?_).trans ?_
  · filter_upwards [pos] with y p
    change ‖g y * signedTest e y‖ ≤ g y * velocityWeight e a y + g y * d
    rw [norm_mul,Real.norm_of_nonneg p,Real.norm_eq_abs,←mul_add]
    exact mul_le_mul_of_nonneg_left (gate_error pa _ _ _) p
  rw [integral_add' iv (i.mul_const d),integral_mul_const]
  refine add_le_add le_rfl ?_
  have l : (∫ y, g y ∂Species.μ) ≤ cellCap L M := (le_abs_self _).trans mass
  exact (mul_le_mul_of_nonneg_right l (show 0 ≤ d by unfold d; positivity)).trans_eq
    (by unfold glance d; ring)

end Conduction.Transit.Flux
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
