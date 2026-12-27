/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnProjectTestContinue
public import PlasmaLean.Design.CircularMovingGraphRelColumnExtract

/-! # One momentum threshold for all supported neutral launch pairs -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species Average RelJump
open scoped NNReal ENNReal
open Cone Kernel.Local.Reaction Planar

namespace Column

variable {q : Fin 6 → ℝ} {e M P T D L : ℝ} {par : Parameters}

/-- The worst initial charged number plus energy permitted by the common
amplitude and momentum bounds. It depends on neither interface trace. -/
def launchEnvelope (M P : ℝ) :=
  Species.μ.real (CapLocal.slab P) * (|M| * (1+|P|))

theorem launchEnvelope_nonneg (M P : ℝ) : 0 ≤ launchEnvelope M P :=
  mul_nonneg measureReal_nonneg (by positivity)

theorem weight_upper (y : Species.Momentum) (o : y.2 ∈ closedBall 0 P) :
    Kinetic.weight y ≤ 1+|P| := by
  have h := masses_pos y.1
  have a : Kinetic.cost y ≤ ‖y.2‖ := by
    rw [Kinetic.cost,shellK,sub_le_iff_le_add]
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith [mul_nonneg h.le (norm_nonneg y.2)]⟩
  unfold Kinetic.weight
  split
  · positivity
  exact add_le_add_right (a.trans ((mem_closedBall_zero_iff.mp o).trans (le_abs_self _))) _

theorem seed_energy_upper {l : Seed q} (h : Fits l M P) :
    integralTest Kinetic.weight (seedCell l) ≤ launchEnvelope M P := by
  let g := (CapLocal.slab P).indicator (fun _ => |M| *(1+|P|))
  have i : Integrable g Species.μ := by
    apply (integrable_indicator_iff (CapLocal.slab_compact P).measurableSet).mpr
    exact integrableOn_const (CapLocal.slab_compact P).measure_lt_top.ne
  have e : ∫ y, g y ∂Species.μ = launchEnvelope M P := by
    unfold g
    rw [integral_indicator (CapLocal.slab_compact P).measurableSet,setIntegral_const,smul_eq_mul]
    rfl
  rw [← e]
  have c : Continuous Kinetic.weight := continuous_prod_of_discrete_left.mpr Kinetic.weight_cont
  apply integral_mono_ae (seedCell_integrable l c) i
  filter_upwards [seedCell_ae l] with y j
  rw [j]
  by_cases a : y ∈ CapLocal.slab P
  · rw [show g y = _ from indicator_of_mem a _]
    exact (mul_le_mul_of_nonneg_left (weight_upper y a.2) (l.nonneg y)).trans
      (mul_le_mul_of_nonneg_right ((h y).1.trans (le_abs_self _)) (by positivity))
  rw [show g y = 0 from indicator_of_notMem a _,(h y).2 (fun u => a ⟨mem_univ _,u⟩),zero_mul]

theorem launchCeiling_le {l r : Seed q} (h : Fits l M P) (j : Fits r M P) :
    launchCeiling l r ≤ launchEnvelope M P :=
  max_le (launchEnvelope_nonneg M P) (max_le (seed_energy_upper h) (seed_energy_upper j))

def drivenEnvelope (e M P D T : ℝ) (par : Parameters) :=
  Kinetic.ceiling e (launchEnvelope M P+D^2/2) (3899*par.rate) T

theorem driven_le {l r : Seed q} (h : Fits l M P) (j : Fits r M P) (pt : 0 ≤ T) :
    Kinetic.ceiling e (launchCeiling l r+D^2/2) (3899*par.rate) T ≤
    drivenEnvelope e M P D T par := by
  unfold drivenEnvelope Kinetic.ceiling
  have a := launchCeiling_le h j
  gcongr

/-- A single explicit cap works across all trace pairs, even before the
side states, limiting stop, or angular sequence have been chosen. -/
def referenceCap (e M P D T : ℝ) (par : Parameters) :=
  max |P| (P+‖charges e‖*(D+drivenEnvelope e M P D T par+1)*T) + 1

theorem referenceCap_pos (e M P D T : ℝ) (par : Parameters) :
    0 < referenceCap e M P D T par :=
  (abs_nonneg P).trans_lt ((le_max_left _ _).trans_lt (lt_add_one _))

theorem referenceCap_lt (e M P D T : ℝ) (par : Parameters) :
    P < referenceCap e M P D T par :=
  (le_abs_self P).trans_lt ((le_max_left _ _).trans_lt (lt_add_one _))

theorem referenceCap_large {l r : Seed (charges e)} (h : Fits l M P) (j : Fits r M P)
    (pt : 0 ≤ T) (D : ℝ) (par : Parameters) :
    P+‖charges e‖*(D+Kinetic.ceiling e (launchCeiling l r+D^2/2) (3899*par.rate) T+1)*T <
      referenceCap e M P D T par := by
  have i := driven_le (e:=e) (D:=D) (par:=par) h j pt
  refine lt_of_le_of_lt ?_ ((le_max_right _ _).trans_lt (lt_add_one _))
  gcongr

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
