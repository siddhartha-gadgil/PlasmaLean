/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedCalibrated

/-! # Exact recovery of the six-species launch away from the correcting collars -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Kernel

variable {a : Preparation} {c N : ℝ} (z : Zone a c N)

def Densities.val (f : Densities) (y : Flight.Species.Momentum) :=
  (![f.D,f.T,f.E,0,0,0] : Fin 6 → Space → ℝ) y.1 y.2

theorem vanishing {μ : Measure Space} (F : Packet μ) (n : μ.real univ = 0) (u : Space) :
    F.f u = 0 := by
  by_contra h
  have b := integral_pos_of_integrable_nonneg_ne_zero (μ:=volume) F.c
    (F.c.integrable_of_hasCompactSupport F.k) F.p h
  rw [F.mass,n] at b
  exact (lt_irrefl _ b)

theorem unmodulated (q d : ℝ) :
    ((calibrated z).profile q 1 (32*d) 0 0).val = distribution z d := by
  have y : (calibrated z).number 1 (32*d) 0 = d := by
    rw [Mixture.number,Moments.count,calibrated_total]
    simp [thirdTrace]
  have z₃ := vanishing (packets z 3)
    (show (initialLaw z 3).real univ = 0 from congrFun (initial_counts z) 3)
  have z₄ := vanishing (packets z 4)
    (show (initialLaw z 4).real univ = 0 from congrFun (initial_counts z) 4)
  have z₅ := vanishing (packets z 5)
    (show (initialLaw z 5).real univ = 0 from congrFun (initial_counts z) 5)
  have e (u : Space) (h : Moments) : shape d 0 (h.adjust weights 1) (axes 0) u = d := by
    rw [shape,h.adjusted,deviator]
    simp [thirdTrace]
  funext p
  rcases p with ⟨i,u⟩
  dsimp only [Mixture.profile]
  rw [y]
  fin_cases i <;> simp [Densities.val,Mixture.modulate,Layer.density,Moments.deuteron,
    Moments.electron,e,distribution,calibrated,normalize,z₃,z₄,z₅] <;> ring

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
