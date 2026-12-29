/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinDiluteMaxwellGauss

/-! # Magnetic Gauss law for every Duhamel trace -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal


namespace DiluteMaxwell

open Bath.Burn.Rel.Einstein Grey

open Fields.QSRank Discrepancy.Rays.Maxwell
open scoped Interval

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {pr : Rel.Kernel.Preparation} {a c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone pr c 1} {y : Rel.Kernel.Zone pr c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract

open Spatial Stress Forms
open scoped RealInnerProductSpace

open Vacuum CoilControl.SmoothBoundary Real
open MeteredRun
open MaxwellGroup Discrepancy.Rays.Maxwell.Actual


variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V D W : Set Space}
    {μ p₁ p₂ β C₁ δ : ℝ}
variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}
open MaxwellGroup.Kirchhoff

section
variable {a : Space → ℝ}

theorem magnetic_gradient (c : ContDiff ℝ ∞ a)
    (ψ : ScalarTest) (e : ∀ x, ψ x = (a x:ℂ)) (x : Space) :
    gradients 0 ψ x = MaxwellGroup.magnetic (gradient a x) := by
  have h (i) : lineDeriv ℝ ψ x (coord i) = (gradient a x i : ℂ) := by
    have g := Complex.ofRealCLM.hasFDerivAt.comp x
      ((c.differentiable (by simp) x).hasFDerivAt)
    rw [show Complex.ofRealCLM ∘ a = ⇑ψ from (funext e).symm] at g
    rw [g.differentiableAt.lineDeriv_eq_fderiv,g.fderiv,ContinuousLinearMap.comp_apply,
      ← inner_gradient_left,coord,EuclideanSpace.inner_single_right]
    simp
  ext i
  fin_cases i <;> simp [gradients,part_apply,h,MaxwellGroup.magnetic] <;> simp [lineDeriv]

theorem magnetic_probe (ca : ContDiff ℝ ∞ a) (ka : HasCompactSupport a) :
    ∃ ψ : ScalarTest, HasCompactSupport (⇑ψ) ∧ ∀ V : MaxwellGroup.State,
      (∫ x, fderiv ℝ a x (readB (V x))) =
        (inner ℂ ((gradients 0 ψ).toLp 2 volume) V).re := by
  let ψ := (ka.comp_left (map_zero Complex.ofRealCLM)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp ca)
  refine ⟨ψ,ka.comp_left (map_zero Complex.ofRealCLM),fun V => ?_⟩
  rw [L2.inner_def,← Complex.reCLM_apply,← Complex.reCLM.integral_comp_comm
    (L2.integrable_inner _ _)]
  apply integral_congr_ae
  filter_upwards [(gradients 0 ψ).coeFn_toLp (p:=2) (by norm_num)] with x l
  rw [l,magnetic_gradient ca ψ (fun _ => rfl),Complex.reCLM_apply,
    ← inner_gradient_left,real_inner_comm,← pair_readB,← inner_conj_symm]
  exact Complex.conj_re _


end

def wave (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol) (t : ℝ) :=
  forced (r.run.run 0).u₀ (fun u => -r.run.J u) t

theorem solenoidal (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 10) {f : Space → ℝ}
    (cf : ContDiff ℝ ∞ f) (kf : HasCompactSupport f) :
    (∫ z, fderiv ℝ f z (readB (wave r t z))) = 0 := by
  obtain ⟨ψ,k,l⟩ := magnetic_probe cf kf
  have h := (r.run.run 0).prepared.2.2 0 ψ k
  rw [MaxwellGroup.divergence,neg_eq_zero] at h
  let Y := (gradients 0 ψ).toLp 2 volume
  have i : IntervalIntegrable (fun u => inner ℂ Y (r.run.J u)) volume 0 t :=
    ((innerSL ℂ Y).integrable_comp r.run.whole.timeInt).intervalIntegrable
  unfold Y at i
  rw [l,wave,MaxwellGroup.gauss (g := fun u => -r.run.J u) _ r.run.whole.timeInt.neg.intervalIntegrable
    (gradient_graph 0 ψ),h,zero_add]
  simp_rw [inner_neg_right]
  rw [intervalIntegral.integral_neg,Complex.neg_re,neg_eq_zero,← Complex.reCLM_apply,
    ← Complex.reCLM.intervalIntegral_comp_comm i,intervalIntegral.integral_of_le ht.1]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2)
    r.run.whole.current] with u hu
  rw [Complex.reCLM_apply,← l]
  apply integral_eq_zero_of_ae
  filter_upwards [hu] with z hz
  rw [hz,source_pure,map_zero]
  rfl

end DiluteMaxwell
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
