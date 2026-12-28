/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySupAngular

/-! # Signed jump source and exponential Volterra estimate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Mild.Pulse Pulse.Retarded MaxwellGroup.Kirchhoff
open Average (V V_smooth)

namespace Stability

namespace Supremum


variable {x₀ : Total} {T ρ P M N R J δ l B : ℝ}
    {G : ℝ → Cell → Cell} {m q : Fin 6 → ℝ} {pm : ∀ i, 0 < m i}
    {D H : Flight.Field} {a : Mild.Source q T ρ M N P G}
    {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {χ : Pulse.Weight} {Y : Pulse.Exterior.Profile} {V₀ : ℝ → Cell}
    {b : Space} {t : ℝ} {f g : ℝ → Total}

variable {A L I E K W U C : ℝ}

variable {F : Symbol} {c : Retarded.Profile} {κ : Space → ℝ}

variable {k : MaxwellGroup.Kernel} {p : 0 ≤ T}
    {u₀ : MaxwellGroup.State} {u : MaxwellGroup.History T}

open Rel.Kernel.Local.Reaction (allSlots)

variable {x : Total} {s S X : ℝ}


theorem Signed.net (r : Signed T m q pm D H f (signedSource h δ f g))
    (e : Smooth F) (a : Probe b J t κ) (hs : s ∈ Icc 0 T)
    (o : Cutoff L (f s)) (w : Ray) :
    let ψ := rayTest κ t w (Retarded.multiplier m F w)
    Pulse.moment ψ s (signedSource h δ f g s) = Pulse.moment ψ s (g s) +
      Pulse.moment ψ s ((multi h δ).generator 1 δ (f s)) := by
  intro ψ
  obtain ⟨J,cp,l⟩ := r.support
  have n := moment_int (φ := ψ)
    (fun i => (ray_smooth a.smooth t w (normal_slot pm e w) i).continuous)
    (w := signedSource h δ f g s) cp ((l _ hs).mono fun _ x v => (x v).2)
  have j := (ray_adjoint pm e h a.smooth a.compact o δ t s w).1
  rw [← sub_eq_iff_eq_add]
  unfold Pulse.moment
  rw [← integral_sub n j]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add (g s) ((multi h δ).generator 1 δ (f s))] with z d
  rw [signedSource,d,Pi.add_apply,add_mul,add_sub_cancel_right]

theorem exponential_integral {y : ℝ → ℝ}
    (ht : 0 ≤ t) (p : 0 < l) (a : 0 ≤ A)
    (v : ∀ s ∈ Ioo 0 t, |y s| ≤ A*Real.exp (l*s)) :
    |∫ s in (0:ℝ)..t, y s| ≤ A*Real.exp (l*t)/l := by
  have c : Continuous (fun s => A*Real.exp (l*s)) := by fun_prop
  have u : |∫ s in (0:ℝ)..t, y s| ≤ ∫ s in (0:ℝ)..t, A*Real.exp (l*s) := by
    rw [← Real.norm_eq_abs,intervalIntegral.integral_of_le ht,intervalIntegral.integral_of_le ht]
    apply norm_integral_le_of_norm_le (c.intervalIntegrable 0 t).1
    have et : ∀ᵐ s : ℝ, s ≠ t := by simp [ae_iff]
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae et] with s h j
    exact (Real.norm_eq_abs _).trans_le (v s ⟨h.1,h.2.lt_of_ne j⟩)
  refine u.trans ?_
  have f : Continuous (fun s => Real.exp (l*s)*l) := by fun_prop
  have d : ∀ s : ℝ, HasDerivAt (fun v => Real.exp (l*v)) (Real.exp (l*s)*l) s := by
    intro s
    simpa using ((hasDerivAt_id' s).const_mul l).exp
  have i := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => d s) (f.intervalIntegrable 0 t)
  rw [intervalIntegral.integral_mul_const,mul_zero,Real.exp_zero] at i
  rw [intervalIntegral.integral_const_mul,le_div_iff₀ p,mul_assoc,i]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) a

end Supremum

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
