/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCutKinetic

/-! # Capped kinetic law with an integrable angular singularity -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace Cuts
open Metric
open PhaseMoment

/-- The singularity allowed after applying the angular operator to a smooth test. -/
def angularWeight (p : Space) := ‖p‖ ^ (-(2:ℝ))

theorem angular_integrable (R : ℝ) : Integrable angularWeight (cap R) := by
  have h : Module.finrank ℝ Space = 3 := by simp [Space]
  apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := 2) (by rw [h]; norm_num)
    (by rw [h]; norm_num)
  · exact ae_of_all _ fun p => by
      rw [angularWeight,Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),one_mul]
  · unfold angularWeight
    exact (by fun_prop : Measurable _).aestronglyMeasurable

def part (f : PhaseMoment.Field ℝ) (h : Space → ℝ) : PhaseMoment.Field ℝ := fun t x p => h p * f t x p

def transport (f : PhaseMoment.Field ℝ) (V : Space → Space) (h : Space → ℝ) : PhaseMoment.Field Space :=
  fun t x p => (h p * f t x p) • V p

def forcing (f S : PhaseMoment.Field ℝ) (A : PhaseMoment.Field Space) (Ω : (Space → ℝ) → Space → ℝ)
    (h : Space → ℝ) : PhaseMoment.Field ℝ :=
  fun t x p => h p * S t x p + (fderiv ℝ h p (A t x p) + Ω h p) * f t x p

/-- Phase equation on a finite momentum ball. Coefficients can be extended by
zero in space or time away from the observed cylinder. Tests are smooth on
momentum space and evaluated only inside the cap. -/
structure Capped (W : Set Space) where
  R : ℝ
  pos : 0 < R
  M : ℝ
  nonneg : 0 ≤ M
  f : PhaseMoment.Field ℝ
  S : PhaseMoment.Field ℝ
  A : PhaseMoment.Field Space
  V : Space → Space
  Ω : (Space → ℝ) → Space → ℝ
  velocity : ContDiff ℝ ∞ V
  density : Measurable (fun z : (ℝ × Space) × Space => f z.1.1 z.1.2 z.2)
  source : Measurable (fun z : (ℝ × Space) × Space => S z.1.1 z.1.2 z.2)
  acceleration : Measurable (fun z : (ℝ × Space) × Space => A z.1.1 z.1.2 z.2)
  bd : ∀ t x, ∀ᵐ p ∂cap R, f t x p ∈ Icc (0:ℝ) M ∧ ‖S t x p‖ ≤ M ∧ ‖A t x p‖ ≤ M
  angular : ∀ h, ContDiff ℝ ∞ h → Measurable (Ω h) ∧
    ∃ C : ℝ, ∀ᵐ p ∂cap R, ‖Ω h p‖ ≤ C * (1 + angularWeight p)
  law : ∀ h, ContDiff ℝ ∞ h → Equation W R (part f h) (forcing f S A Ω h) (transport f V h)

namespace Capped
variable {W : Set Space} (u : Capped W) {h : Space → ℝ}

theorem bounded {G : Type} [NormedAddCommGroup G] {w : Space → G} (c : Continuous w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ p ∂cap u.R, ‖w p‖ ≤ C := by
  obtain ⟨C,b⟩ := (isCompact_closedBall (0:Space) u.R).exists_bound_of_continuousOn c.continuousOn
  exact ⟨|C|,abs_nonneg _, (ae_restrict_mem measurableSet_ball).mono fun p hp =>
    (b p (ball_subset_closedBall hp)).trans (le_abs_self _)⟩

theorem parts (c : ContDiff ℝ ∞ h) : Major u.R (part u.f h) := by
  obtain ⟨C,pc,b⟩ := u.bounded c.continuous
  refine ⟨(c.continuous.measurable.comp measurable_snd).mul u.density,?_⟩
  refine ⟨fun _ => C*u.M,integrable_const _,fun t x => ?_⟩
  filter_upwards [b,u.bd t x] with p hp hq
  rw [part,norm_mul,Real.norm_of_nonneg hq.1.1]
  exact mul_le_mul hp hq.1.2 hq.1.1 pc

theorem flows (c : ContDiff ℝ ∞ h) : Major u.R (transport u.f u.V h) := by
  obtain ⟨C,pc,b⟩ := u.bounded c.continuous
  obtain ⟨V,_,v⟩ := u.bounded u.velocity.continuous
  refine ⟨((u.parts c).meas.smul (u.velocity.continuous.measurable.comp measurable_snd)),
    fun _ => C*u.M*V,integrable_const _,fun t x => ?_⟩
  filter_upwards [b,v,u.bd t x] with p hp hV hq
  rw [transport,norm_smul,norm_mul,Real.norm_of_nonneg hq.1.1]
  exact mul_le_mul (mul_le_mul hp hq.1.2 hq.1.1 pc) hV (norm_nonneg _) (mul_nonneg pc u.nonneg)

theorem forces (c : ContDiff ℝ ∞ h) : Major u.R (forcing u.f u.S u.A u.Ω h) := by
  obtain ⟨C,pc,b⟩ := u.bounded c.continuous
  have df := c.continuous_fderiv (by simp)
  obtain ⟨D,pd,q⟩ := u.bounded df
  obtain ⟨m,K,l⟩ := u.angular h c
  have mb : Measurable (fun z : (ℝ × Space) × Space =>
      fderiv ℝ h z.2 (u.A z.1.1 z.1.2 z.2)) := by
    have ma := u.acceleration
    fun_prop
  refine ⟨((c.continuous.measurable.comp measurable_snd).mul u.source).add
    ((mb.add (m.comp measurable_snd)).mul u.density),?_,?_,fun t x => ?_⟩
  · exact fun p => C*u.M + (D*u.M + K*(1+angularWeight p))*u.M
  · exact (integrable_const _).add (((integrable_const _).add
      (((integrable_const _).add (angular_integrable _)).const_mul K)).mul_const _)
  filter_upwards [b,q,l,u.bd t x] with p hp hD hK hq
  unfold forcing
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul hp hq.2.1 (norm_nonneg _) pc
  rw [norm_mul,Real.norm_of_nonneg hq.1.1]
  have e := (norm_add_le _ _).trans (add_le_add
    (((fderiv ℝ h p).le_opNorm (u.A t x p)).trans
      (mul_le_mul hD hq.2.2 (norm_nonneg _) pd)) hK)
  exact mul_le_mul e hq.1.2 hq.1.1 ((norm_nonneg _).trans e)

/-- A velocity-integrated moment in physical space. -/
def moment (h : Space → ℝ) := PhaseMoment.mean u.R (part u.f h)

theorem balance (c : ContDiff ℝ ∞ h) :
    ∃ M, Balance W 10 M (u.moment h)
      (PhaseMoment.mean u.R (forcing u.f u.S u.A u.Ω h))
      (PhaseMoment.mean u.R (transport u.f u.V h)) :=
  spatial (u.parts c) (u.forces c) (u.flows c) (u.law h c)

theorem weak (c : ContDiff ℝ ∞ h) : Cube.Weak W (u.moment h) := by
  obtain ⟨M,m⟩ := u.balance c
  exact ⟨M,_,_,m⟩

def number := u.moment (fun _ => 1)

def current (b : ℝ) (t : ℝ) (x : Space) :=
  b • PhaseMoment.mean u.R (transport u.f u.V (fun _ => 1)) t x

theorem current_component (b : ℝ) (i : Fin 3) :
    (fun t x => u.current b t x i) = u.moment (fun p => b * u.V p i) := by
  funext t x
  let P := b • (EuclideanSpace.proj (𝕜 := ℝ) i)
  have e := P.integral_comp_comm ((u.flows (h := fun _ => 1) contDiff_const).slice t x)
  refine Eq.trans e.symm (integral_congr_ae (ae_of_all _ fun p => ?_))
  simp [P,transport,part]
  ring

theorem moments {b V : ℝ} (v : ∀ᵐ p ∂cap u.R, ‖b • u.V p‖ ≤ V) :
    Cube.Moments W V u.number (u.current b) := by
  have m := u.flows (h := fun _ => 1) contDiff_const
  refine ⟨u.weak contDiff_const,fun i => ?_,fun t _ => ?_,fun t _ => ?_⟩
  · rw [u.current_component b i]
    exact u.weak (contDiff_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp u.velocity))
  · exact (measurable_const (a := b)).smul (m.meas_mean.comp
      ((measurable_const (a := t)).prodMk measurable_id))
  filter_upwards with x
  constructor
  · exact integral_nonneg_of_ae ((u.bd t x).mono fun p hp => mul_nonneg zero_le_one hp.1.1)
  unfold current number moment PhaseMoment.mean
  rw [← integral_smul,← integral_mul_const]
  refine norm_integral_le_of_norm_le
    (((u.parts (h := fun _ => 1) contDiff_const).slice t x).mul_const V) ?_
  filter_upwards [u.bd t x,v] with p hp vp
  simp only [transport,part,one_mul]
  rw [smul_comm,norm_smul,Real.norm_of_nonneg hp.1.1]
  exact mul_le_mul_of_nonneg_left vp hp.1.1

end Capped
end Cuts
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
