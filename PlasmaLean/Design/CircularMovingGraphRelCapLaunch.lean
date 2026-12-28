/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMildWall
public import PlasmaLean.Design.CircularMovingGraphRelCapLocalObserve
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothUnit
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Decay

/-! # Smoothed spatial evolution for the same thick-coil equilibrium -/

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


open Burn.Operating Bath.Burn
open Bath.Burn.Rel.Kernel



open Rel.Flight.Species Rel.Mild RelBackground MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Metric InnerProductSpace
variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A B D E : AnglePoint → Space}
  {μ : ℝ} {a : Preparation} {c : ℝ} {H : Space → Space}

namespace LaunchCap
variable (v : TraceVacuum l j A B D E)

theorem correction : ∃ C : ℝ, ∀ x, ‖v.correction.Y x‖ ≤ C := by
  let O := core v.S v.w
  have cp : IsCompact (closure O) := v.dom.co
  obtain ⟨R,h⟩ := cp.exists_bound_of_continuousOn (continuous_id (X := Space)).continuousOn
  obtain ⟨C,g⟩ := (isCompact_closedBall (0:Space) (R+1)).exists_bound_of_continuousOn
    v.correction.cy.continuous.continuousOn
  let Z := ∫ y in Oᶜ, ‖v.correction.Y y‖^2
  have p : 0 < volume.real (ball (0:Space) 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne
  refine ⟨max C (√(Z / volume.real (ball (0:Space) 1))),fun x => ?_⟩
  by_cases hx : x ∈ closedBall (0:Space) (R+1)
  · exact (g x hx).trans (le_max_left ..)
  rw [mem_closedBall_zero_iff,not_le] at hx
  have sub : closedBall x 1 ⊆ (closure O)ᶜ := by
    intro y hy m
    have q : ‖y‖ ≤ R := h y m
    rw [mem_closedBall,dist_comm,dist_eq_norm] at hy
    linarith [norm_le_norm_sub_add x y]
  have vac : VacuumField (closure O)ᶜ v.correction.Y := v.correction.vacuum
    isClosed_closure.isOpen_compl (fun _ m h => m (subset_closure h))
  have z := (vac.harmonicOnNhd.mono sub).measureReal_ball_mul_norm_sq_le_setIntegral (μ:=volume)
  rw [Measure.addHaar_real_ball volume x zero_le_one,one_pow,one_mul] at z
  have d : ball x 1 ⊆ Oᶜ := ball_subset_closedBall.trans (sub.trans (compl_subset_compl.mpr subset_closure))
  have r : IntegrableOn (fun y => ‖v.correction.Y y‖^2) Oᶜ :=
    (memLp_two_iff_integrable_sq_norm v.finite.aestronglyMeasurable).mp v.finite
  apply le_trans _ (le_max_right ..)
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ p,mul_comm]
  exact z.trans (setIntegral_mono_set r (ae_of_all _ fun _ => sq_nonneg _)
    (ae_of_all _ fun _ a => d a))

theorem step_bound {C : ℝ} (bound : ∀ x, ‖H x‖ ≤ C) :
    ∃ F : ℝ, 0 ≤ F ∧ ∀ x, ‖(v.field H-H) x‖ ≤ F := by
  classical
  obtain ⟨i,h⟩ := v.dom.ci.exists_bound_of_continuousOn
    (v.coreVac.contDiffOn.continuousOn.mono v.dom.first)
  obtain ⟨o,k⟩ := (v.dom.co.inter_right v.dom.oi.isClosed_compl).exists_bound_of_continuousOn
    (v.shellVac.contDiffOn.continuousOn.mono v.dom.middle)
  obtain ⟨d,b⟩ := correction v
  refine ⟨max (max (i+C) (o+C)) d, (norm_nonneg _).trans ((b 0).trans (le_max_right ..)),?_⟩
  intro x
  rw [Pi.sub_apply,TraceVacuum.field]
  by_cases p : x ∈ core v.R v.z
  · rw [piecewise_eq_of_mem _ _ _ p]
    exact (norm_sub_le ..).trans ((add_le_add (h x (subset_closure p)) (bound x)).trans
      ((le_max_left ..).trans (le_max_left ..)))
  rw [piecewise_eq_of_notMem _ _ _ p]
  by_cases q : x ∈ core v.S v.w
  · rw [piecewise_eq_of_mem _ _ _ q]
    exact (norm_sub_le ..).trans ((add_le_add (k x ⟨subset_closure q,p⟩) (bound x)).trans
      ((le_max_right ..).trans (le_max_left ..)))
  rw [piecewise_eq_of_notMem _ _ _ q,Pi.add_apply,add_sub_cancel_left]
  exact (b x).trans (le_max_right ..)

/-- Constants belong to a fixed winding and do not involve the spatial dilation. -/
structure Bounds (v : TraceVacuum l j A B D E) (H : Space → Space) (C : ℝ) : Prop where
  pos : 0 ≤ C
  incident : ∀ x, ‖H x‖ ≤ C
  step : ∀ x, ‖magnetic ((v.field H-H) x)‖ ≤ C

theorem winding {J : Space → Space} (b : BoundedWinding μ J) :
    ∃ C, Bounds v (volumeField μ J) C := by
  obtain ⟨_,d,h⟩ := b.bounded
  obtain ⟨F,p,f⟩ := step_bound v (fun x => (h x).2)
  refine ⟨max d (‖magnetic‖ * F),⟨le_trans (by positivity) (le_max_right ..),
    fun x => (h x).2.trans (le_max_left ..),fun x => ?_⟩⟩
  exact (magnetic.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (f x)
    (norm_nonneg _)).trans (le_max_right ..))

theorem finite {n : ℕ} (m : Fin n → Mount) {ρ : ℝ} (clear : ∀ i, (m i).Clear K ρ)
    (κ : ℝ) (amps : Fin n → ℝ) :
    ∃ C, Bounds v (volumeField κ (totalCurrent m ρ amps)) C :=
  winding v (bounded_winding m clear κ amps)

variable {v : TraceVacuum l j A B D E} {C : ℝ} {x : Zone a c 1} {y : Zone a c 0.9}
    {e d M P R L : ℝ} {w : Total} {u₀ : MaxwellGroup.State}
    {k : MaxwellGroup.Kernel} {h : ℝ} {G : Rel.Flight.Field}

theorem Bounds.initial (b : Bounds v H C) (i : Initialized v H x y e d M P R L w u₀) :
    ∀ᵐ z, ‖u₀ z‖ ≤ C := by
  filter_upwards [i.2.2.1] with z hz
  rw [hz,Function.comp_apply]
  exact b.step _

theorem mass (unit : k.UnitAt h) : (∫ x, ‖k.f x‖) ≤ 1 := by
  simp_rw [Real.norm_of_nonneg (unit.pos _)]
  exact unit.mass.le

theorem Bounds.background (b : Bounds v H C) (unit : k.UnitAt h)
    (bg : ∀ t x, G.val t x = ∫ y, k.f (x-y) • (H ∘ Dilation.back L) y)
    (t : ℝ) (z : Space) : ‖G.val t z‖ ≤ C := by
  rw [bg]
  have i := ((integrable_comp_sub_left (fun x => ‖k.f x‖) z).mpr (CapLocal.kernel_int k)).mul_const C
  refine (norm_integral_le_of_norm_le i ?_).trans ?_
  · filter_upwards with x
    rw [norm_smul,Function.comp_apply]
    exact mul_le_mul_of_nonneg_left (b.incident _) (norm_nonneg _)
  rw [integral_mul_const,integral_sub_left_eq_self (fun x => ‖k.f x‖)]
  exact mul_le_of_le_one_left b.pos (mass unit)

variable {T N γ Z P₁ : ℝ} {p : 0 ≤ T} {F : ℝ → Total → Total}
    {u : History T} {f : ℝ → Total}

def fieldBudget (C T Z P₁ e r : ℝ) :=
  √(volume.real (ball (0 : Space) (r+T))) * C +
    T * (√(volume.real (ball (0 : Space) (r+T))) * CapLocal.ceiling (charges e) Z P₁)

theorem Bounds.local_field {base : Total} (b : Bounds v H C) (i : Initialized v H x y e d M P R L base u₀)
    (unit : k.UnitAt h)
    (sol : Evolution masses (charges e) masses_pos k p G γ M N F w u₀ u f)
    (pos : 0 ≤ Z) (cap : ∀ t ∈ Icc 0 T, M+t*N ≤ Z)
    (off : ∀ t ∈ Icc 0 T, ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 P₁ → f t z = 0)
    (z : Space) (r : ℝ) (pr : 0 ≤ r) (t : MaxwellGroup.Window T) :
    ‖localization z r (u t)‖ ≤ fieldBudget C T Z P₁ e r := by
  refine (CapLocal.local_field k sol (mass unit) pos cap off z r t).trans ?_
  refine (add_le_add_left (CapLocal.local_cap z le_rfl b.pos (b.initial i)) _).trans ?_
  unfold fieldBudget
  rw [Measure.addHaar_real_ball volume z (add_nonneg pr p),
    Measure.addHaar_real_ball volume 0 (add_nonneg pr p)]

def observedBudget (C T Z P₁ e r : ℝ) :=
  let Q := fieldBudget C T Z P₁ e (r+1)
  Q^2 + (2*‖readB‖^2 * Q^2 + 2*(volume.real (ball (0:Space) r) * C^2))

theorem Bounds.observed {base : Total} (b : Bounds v H C) (i : Initialized v H x y e d M P R L base u₀)
    (unit : k.UnitAt h) (ph : h ≤ 1)
    (bg : ∀ t x, G.val t x = ∫ y, k.f (x-y) • (H ∘ Dilation.back L) y)
    (sol : Evolution masses (charges e) masses_pos k p G γ M N F w u₀ u f)
    (pos : 0 ≤ Z) (cap : ∀ t ∈ Icc 0 T, M+t*N ≤ Z)
    (off : ∀ t ∈ Icc 0 T, ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 P₁ → f t z = 0)
    (z : Space) (r : ℝ) (pr : 0 ≤ r) (t : ℝ) :
    (∫ x in ball z r, ‖(Rel.Flight.Species.E k p u).val t x‖^2) +
      (∫ x in ball z r, ‖(Rel.Flight.Species.B k p G u).val t x‖^2) ≤
      observedBudget C T Z P₁ e r := by
  have i₀ := b.local_field i unit sol pos cap off z (r+1) (by positivity) (projIcc 0 T p t)
  have d (x : Space) (hx : 1 < ‖x‖) := unit.radius x (ph.trans hx.le)
  have a : (∫ x in ball z r, ‖G.val t x‖^2) ≤ volume.real (ball (0:Space) r) * C^2 := by
    have j : IntegrableOn (fun _ : Space => C^2) (ball z r) := integrableOn_const measure_ball_lt_top.ne
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) j
      (ae_of_all _ fun x => pow_le_pow_left₀ (norm_nonneg _) (b.background unit bg t x) 2)).trans ?_
    rw [setIntegral_const,smul_eq_mul,Measure.addHaar_real_ball volume z pr,
      Measure.addHaar_real_ball volume 0 pr]
  refine (add_le_add (CapLocal.readE_local k p u (mass unit) d z r t)
    (CapLocal.readB_local k p u G (mass unit) d z r t)).trans ?_
  unfold observedBudget
  dsimp only
  gcongr

end LaunchCap
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
