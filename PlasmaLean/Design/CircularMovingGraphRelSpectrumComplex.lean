/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpectrumChannels

/-! # Streaming identity for velocity averaging -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal ENNReal RealInnerProductSpace ContDiff

open Average (Spacetime Channel tests jumps)
theorem decompose {g : XP → ℂ} {u v : XP → ℝ} (i : Integrable u volume) (j : Integrable v volume)
    (P : ℝ) (off : ∀ z : XP, z.2 ∉ closedBall 0 P → g z = 0)
    (e : ∀ z, g z = (u z : ℂ) + (v z : ℂ) * Complex.I) :
    (∫ z, g z ∂volume.prod (Average.ν P)) =
    ((∫ z, u z) : ℂ) + ((∫ z, v z) : ℂ) * Complex.I := by
  have a : (volume : Measure Spacetime).prod (Average.ν P) =
      (volume : Measure XP).restrict (univ ×ˢ closedBall 0 P) := by
    rw [Measure.volume_eq_prod,← Measure.prod_restrict,Measure.restrict_univ]
  rw [a,setIntegral_eq_integral_of_forall_compl_eq_zero (s:=univ ×ˢ closedBall 0 P) (fun z h =>
    off z (fun w => h ⟨mem_univ _,w⟩)),funext e,
    integral_add (show Integrable (fun z => (u z : ℂ)) volume from i.ofReal) ((show Integrable (fun z => (v z : ℂ)) volume from j.ofReal).mul_const Complex.I),
    integral_mul_const,integral_complex_ofReal,integral_complex_ofReal]

theorem tests_off {ψ : Space → ℝ} {P : ℝ} (s : tsupport ψ ⊆ closedBall 0 P)
    {v : Space} (h : v ∉ closedBall 0 P) (rate : ℝ → ℝ) (δ : ℝ) (j : Channel) :
    tests rate δ j ψ v = 0 := by
  have e : ψ v = 0 := image_eq_zero_of_notMem_tsupport (fun w => h (s w))
  rcases j with _ | (_|i)
  · exact e
  · have a (k) : ψ (turn (angularStep (rate ‖v‖) δ) k v) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro w
      apply h
      rw [mem_closedBall_zero_iff,← (turnLinear (angularStep (rate ‖v‖) δ) k).norm_map v]
      exact mem_closedBall_zero_iff.mp (s w)
    simp [tests,jumps,a,e]
  have b : fderiv ℝ ψ v = 0 :=
    image_eq_zero_of_notMem_tsupport (fun w => h (s (tsupport_fderiv_subset ℝ w)))
  simp [tests,b]

theorem factor (x : ℂ) (y z : ℝ) :
    x * (y • (z : ℂ)) = ((z * (x.re * y) : ℝ) : ℂ) +
      ((z * (x.im * y) : ℝ) : ℂ) * Complex.I := by
  rw [Complex.real_smul]
  push_cast
  linear_combination - (y : ℂ) * (z : ℂ) * Complex.re_add_im x

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
