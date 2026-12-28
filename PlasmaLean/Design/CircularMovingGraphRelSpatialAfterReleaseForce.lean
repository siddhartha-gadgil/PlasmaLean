/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialAfterReleaseBalance

/-! # Quantitative weak force balance for the nonlinear trajectory -/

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

private theorem localized_force {D bad : Set Space} {f g : Space → ℝ} {k : ℝ}
    (mb : MeasurableSet bad) (fb : volume bad ≠ ⊤) (pk : 0 ≤ k)
    (mf : AEStronglyMeasurable f (volume.restrict D))
    (bf : ∀ᵐ z ∂volume.restrict D, ‖f z‖ ≤ k)
    (ig : IntegrableOn g D) (z : (∫ z in D, g z) = 0)
    (bg : ∀ᵐ z ∂volume.restrict D, ‖g z‖ ≤ k)
    (off : ∀ᵐ z ∂volume.restrict D, z ∉ bad → f z = g z) :
    IntegrableOn f D ∧ ‖∫ z in D, f z‖ ≤ (2*k) * volume.real bad := by
  let G := bad.indicator (fun _ : Space => 2*k)
  have hi : Integrable G volume := (integrable_indicator_iff mb).mpr (integrableOn_const fb)
  have a : ∀ᵐ z ∂volume.restrict D, ‖f z - g z‖ ≤ G z := by
    filter_upwards [bf,bg,off] with z h₁ h₂ h
    by_cases e : z ∈ bad
    · rw [show G z = 2*k from indicator_of_mem e _,two_mul]
      exact (norm_sub_le _ _).trans (add_le_add h₁ h₂)
    rw [show G z = 0 from indicator_of_notMem e _,h e,sub_self,norm_zero]
  have j : Integrable (f - g) (volume.restrict D) :=
    hi.integrableOn.mono' (mf.sub ig.aestronglyMeasurable) a
  have i : IntegrableOn f D := by simpa only [IntegrableOn,sub_add_cancel] using j.add ig
  refine ⟨i,?_⟩
  have e := norm_integral_le_of_norm_le hi.integrableOn a
  rw [integral_sub i ig,z,sub_zero] at e
  have pg : 0 ≤ᵐ[volume] G :=
    ae_of_all _ fun _ => indicator_nonneg (fun _ _ => by positivity) _
  refine e.trans ((setIntegral_le_integral hi pg).trans_eq ?_)
  rw [show G = bad.indicator (fun _ : Space => 2*k) from rfl,integral_indicator mb,
    setIntegral_const,smul_eq_mul,mul_comm]

/-- Spatial divergence of charged plus electromagnetic momentum flux, tested
against compactly supported scalar functions times fixed vectors. The
normalization divides by the cube of physical length. Unit gradient is
measured in physical coordinates. This bounds a weak residual on each
slice, without asserting pointwise force balance or stationarity. -/
def WeakForce (K : ℝ) : Prop :=
  let d := SI.light*Λ
  let D := Dilation.back d ⁻¹' W
  ∀ t ∈ Icc (0:ℝ) 10, ∀ X : Space, ‖X‖ ≤ 1 → ∀ ψ : Space → ℝ,
    ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ D →
    (∀ z, ‖gradient ψ z‖ ≤ 1) →
      IntegrableOn (fun z => r.fluxSI t X (gradient ψ z) z) D ∧
      ‖∫ z in D, r.fluxSI t X (gradient ψ z) z‖ / d^3 ≤ K/d

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A : Set Space} {β C₁ : ℝ}
    (wall : WallData v H pulsePermeability 512696.52288 461426.870592 β i o U V A W Ψ C₁)
    (pl : 0 < Λ) (he : 0 < ε)
variable {B bad : Set Space} {M K₁ : ℝ}
    (d : Observed (Dilation.back (SI.light*Λ) ⁻¹' W) (r.run.run 0).u₀
      (H ∘ Dilation.back Λ) r.run.J K₁)

include wall pl he in
theorem weak_force (hd : d.Every)
    (w : Tube (core v.R v.z) (core v.S v.w) B (SI.light*23) M (SI.light*Λ) bad) :
    r.WeakForce (2 * fluxCap P N L ε K₁ * M) := by
  unfold WeakForce
  intro δ D t ht X hx ψ c k h hy
  have cg : Continuous (gradient ψ) :=
    (InnerProductSpace.toDual ℝ Space).symm.continuous.comp (c.continuous_fderiv one_ne_zero)
  obtain ⟨mf,bf⟩ := r.flux_cap wall d hd ht hx cg hy
  obtain ⟨_,bg⟩ := r.flux_cap wall d hd (left_mem_Icc.mpr (by norm_num : (0:ℝ) ≤ 10)) hx cg hy
  obtain ⟨ig,z⟩ := r.weak_initial wall pl he X ψ c k h
  have off := (r.flux_off_collar wall pl ht).mono fun y a (b : y ∉ bad) =>
    a (fun h => b (collar_subset w (by linarith [ht.2] : t+13 ≤ 23) h)) X (gradient ψ y)
  obtain ⟨i,q⟩ := localized_force w.measurable w.finite (fluxCap_nonneg _ _ _ _ _) mf bf ig z bg off
  have pd : 0 < δ := mul_pos light_pos pl
  refine ⟨i,(div_le_div_of_nonneg_right
    (q.trans (mul_le_mul_of_nonneg_left w.size (mul_nonneg (by norm_num)
      (fluxCap_nonneg _ _ _ _ _)))) (pow_nonneg pd.le 3)).trans_eq ?_⟩
  change 2 * fluxCap P N L ε K₁ * (M*δ^2)/δ^3 = _
  field_simp

include wall he in
/-- The force tolerance and the scale threshold are independent of the sample,
the measurement plan and the sensor radii. The fixed-width exceptional collar
gives the inverse-length rate against bounded gradients. -/
theorem uniform_force {C₀ : ℝ} (b : LaunchCap.Bounds v H C₀)
    (mh : Measurable H) (hL : Q < L) (h : ∀ i, Measurable (rate i))
    (sg : Sample.Singular L rate) (P : Parameters) (N : ℝ)
    (reg : Regular B) (ba : closure B ⊆ core v.R v.z) :
    ∃ Z : ℝ, 0 ≤ Z ∧ ∀ᶠ Λ : ℝ in atTop,
      ∀ {a : Rel.Kernel.Preparation} {c : ℝ} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
        {P₀ R C tol : ℝ} {s : Sensors} (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol),
          r.WeakForce Z := by
  obtain ⟨K₁,_,obs⟩ := CompleteRun.observed b wall mh hL h sg P N (chargeUnit ε)
  obtain ⟨M,pm,good⟩ := common_collar v reg ba
  refine ⟨2 * fluxCap P N L ε K₁ * M,
    mul_nonneg (mul_nonneg (by norm_num) (fluxCap_nonneg _ _ _ _ _)) pm.le,?_⟩
  filter_upwards [obs,good,eventually_gt_atTop 0] with Λ o k p a c x y P₀ R C tol s r
  obtain ⟨d,hd⟩ := o r.run (Dilation.back (SI.light*Λ) ⁻¹' W)
  obtain ⟨bad,w⟩ := k
  exact r.weak_force wall p he d hd w

end MeteredRun
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
