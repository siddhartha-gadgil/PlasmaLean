/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedSpectrum

/-! # Smooth radial seeds from the limiting density and momentum scale -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Column
variable {a : Rel.Kernel.Preparation} {c q l P : ℝ} (z : Rel.Kernel.Zone a c 1)

theorem packet_invariant (i : Fin 6) (x y : Space) (h : ‖x‖ = ‖y‖) :
    (packets z i).f x = (packets z i).f y := by
  have p : (0:ℝ) ∈ Icc 0 10 := by norm_num
  have e : initialLaw z i = speciesLaw z i 0 := by fin_cases i <;> rfl
  have k (F : Packet (initialLaw z i)) : F.f x = F.f y := by
    revert F
    rw [e]
    intro F
    rw [packet_unique F ((inventory z i).packet p)]
    exact (inventory z i).radial 0 _ _ h
  exact k _

theorem isotropic_formula (q l P : ℝ) (i : Fin 6) (x : Space) :
    ((calibrated z).profile q l P 0 0).val (i,x) =
      ((calibrated z).number l P 0 / l^3) * (packets z i).f (l⁻¹ • x) := by
  have z₃ := vanishing (packets z 3)
    (show (initialLaw z 3).real univ = 0 from congrFun (initial_counts z) 3)
  have z₄ := vanishing (packets z 4)
    (show (initialLaw z 4).real univ = 0 from congrFun (initial_counts z) 4)
  have z₅ := vanishing (packets z 5)
    (show (initialLaw z 5).real univ = 0 from congrFun (initial_counts z) 5)
  fin_cases i <;> simp [Mixture.profile,Densities.val,Mixture.modulate,Layer.density,
    Moments.deuteron,Moments.electron,z₃,z₄,z₅,shape,Moments.adjusted,deviator,thirdTrace]
  all_goals simp [calibrated,normalize]; ring

theorem seed_exists (hq : 0 < q) (hl : l ∈ Ioc (0:ℝ) 1) (hp : 0 ≤ P) :
    ∃ f : Species.Seed (charges q), f.val = ((calibrated z).profile q l P 0 0).val ∧
    (∀ i, ContDiff ℝ 1 (fun p => f.val (i,p))) ∧
    ∀ i x y, ‖x‖ = ‖y‖ → f.val (i,x) = f.val (i,y) := by
  obtain ⟨η,_,_,pe,_,_,_,g⟩ := calibrated_tolerance z hq
  obtain ⟨f,h⟩ := g _ hl _ hp 0 0
    (fun _ => by simp only [LinearMap.zero_apply,inner_zero_left,abs_zero]; positivity)
    (by simp only [norm_zero,mul_zero]; positivity)
  refine ⟨f,h.profile,?_,?_⟩
  · intro i
    simp_rw [h.profile,isotropic_formula]
    exact contDiff_const.mul (((smooth_packets z i).of_le (by simp)).comp
      (show ContDiff ℝ 1 (fun p : Space => l⁻¹ • p) by fun_prop))
  intro i x y e
  rw [h.profile,isotropic_formula,isotropic_formula,packet_invariant z i _ (l⁻¹ • y)
    (by rw [norm_smul,norm_smul,e])]

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
