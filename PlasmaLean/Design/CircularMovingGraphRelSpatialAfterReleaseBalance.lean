/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialAfterReleaseFlux

/-! # Exact weak launch balance and localization of the stress residual -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Spatial

variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
  {rate : Fin 6 → ℝ → ℝ} {W : Set Space}

open MaxwellGroup Column
namespace MeteredRun

variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)

open Rel.Kernel Rel.Kernel.Local.Reaction Stress
open scoped RealInnerProductSpace ContDiff
variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A : Set Space} {β C₁ : ℝ}
    (wall : WallData v H pulsePermeability 512696.52288 461426.870592 β i o U V A W Ψ C₁)
    (pl : 0 < Λ) (he : 0 < ε)

include wall pl he in
/-- Weak equilibrium of this exact initial field and charged pressure on
the physically dilated vessel. -/
theorem initial_balance :
    Equilibrium (Dilation.back (SI.light*Λ) ⁻¹' W) (permeability ε)
      (v.pressure 512696.52288 461426.870592 ∘ Dilation.back (SI.light*Λ))
      (magneticUnit ε • (v.field H ∘ Dilation.back (SI.light*Λ))) := by
  obtain ⟨pos,_,⟨Ω,vac,sub,eq⟩,j₁,j₂⟩ := wall.pressure
  have b := v.balance (C := Ωᶜ) (H := H) (by rwa [compl_compl]) (by rwa [compl_compl])
    eq pulsePermeability_pos pos j₁ j₂
  rw [compl_compl] at b
  have pd := mul_pos light_pos pl
  have m := Amplitude.equilibrium (magnetic_positive he) pulsePermeability_pos
    (dilate_equilibrium pd b)
  rw [magnetic_match he] at m
  have inc : Dilation.back (SI.light*Λ) ⁻¹' W ⊆ (fun x => (SI.light*Λ) • x) '' Ω := by
    intro z hz
    exact ⟨Dilation.back (SI.light*Λ) z,sub (interior_subset (wall.wall.inside
      (subset_closure hz))),smul_inv_smul₀ pd.ne' _⟩
  exact ⟨fun ψ c k h => m.1 ψ c k (h.trans inc),fun X ψ c k h => m.2 X ψ c k (h.trans inc)⟩

theorem flux_initial :
    ∀ᵐ z ∂volume, Dilation.back (SI.light*Λ) z ∈ W → ∀ X Y,
      r.fluxSI 0 X Y z = ⟪Y,Stress.row (permeability ε)
        (v.pressure 512696.52288 461426.870592 (Dilation.back (SI.light*Λ) z))
        X (magneticUnit ε • v.field H (Dilation.back (SI.light*Λ) z))⟫ := by
  filter_upwards [r.initial,r.stress_initial] with z a q h X Y
  rw [fluxSI,q X Y,equilibriumStress,(a h).1,(a h).2,fieldFlux_zero,add_zero,fieldFlux_row]

include wall pl he in
theorem weak_initial (X : Space) (ψ : Space → ℝ) (c : ContDiff ℝ 1 ψ)
    (k : HasCompactSupport ψ) (h : tsupport ψ ⊆ Dilation.back (SI.light*Λ) ⁻¹' W) :
    let D := Dilation.back (SI.light*Λ) ⁻¹' W
    IntegrableOn (fun z => r.fluxSI 0 X (gradient ψ z) z) D ∧
      (∫ z in D, r.fluxSI 0 X (gradient ψ z) z) = 0 := by
  intro D
  let F (z : Space) := Stress.row (permeability ε)
    (v.pressure 512696.52288 461426.870592 (Dilation.back (SI.light*Λ) z))
    X (magneticUnit ε • v.field H (Dilation.back (SI.light*Λ) z))
  have md := wall.wall.op.measurableSet.preimage (show Measurable (Dilation.back (SI.light*Λ))
    by unfold Dilation.back; fun_prop)
  have eq : (fun z => r.fluxSI 0 X (gradient ψ z) z) =ᵐ[volume.restrict D]
      fun z => fderiv ℝ ψ z (F z) := by
    filter_upwards [ae_restrict_mem md,ae_restrict_of_ae r.flux_initial] with z hz f
    exact (f hz X _).trans inner_gradient_left
  have a : Integrable (fun z => fderiv ℝ ψ z (F z)) ∧ (∫ z, fderiv ℝ ψ z (F z)) = 0 :=
    (initial_balance wall pl he).2 X ψ c k h
  refine ⟨a.1.integrableOn.congr_fun_ae eq.symm, (integral_congr_ae eq).trans ?_⟩
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).trans a.2
  intro z hz
  rw [fderiv_of_notMem_tsupport ℝ (mt (@h z) hz)]
  rfl

include wall pl in
theorem flux_off_collar {t : ℝ} (ht : t ∈ Icc 0 10) :
    ∀ᵐ z ∂volume.restrict (Dilation.back (SI.light*Λ) ⁻¹' W),
      z ∉ collar v (SI.light*Λ) (SI.light*(t+13)) →
        ∀ X Y, r.fluxSI t X Y z = r.fluxSI 0 X Y z := by
  have md := wall.wall.op.measurableSet.preimage (show Measurable (Dilation.back (SI.light*Λ))
    by unfold Dilation.back; fun_prop)
  have inc : collar v (SI.light*Λ) (SI.light*13) ⊆ collar v (SI.light*Λ) (SI.light*(t+13)) :=
    cthickening_mono (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ht.1) light_pos.le) _
  filter_upwards [ae_restrict_mem md,ae_restrict_of_ae (r.fields_off_collar wall pl ht),
    ae_restrict_of_ae r.initial,ae_restrict_of_ae (r.stress_off_collar ht),
    ae_restrict_of_ae r.stress_initial] with z hz f g a b e X Y
  rw [fluxSI,fluxSI,a (mt (@inc z) e) X Y,b X Y,(f hz e).1,(f hz e).2,(g hz).1,(g hz).2]

end MeteredRun
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
