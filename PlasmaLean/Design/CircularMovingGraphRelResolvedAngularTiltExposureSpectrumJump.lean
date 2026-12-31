/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumScale

/-! # Vanishing jump residual at arbitrary finite and infinite exposures -/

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
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


namespace Exposure
namespace Spectrum

open Rates (scale_small lap_constant_mul timeDer time_profile)
variable {a : Spectrum} {X Y : ℝ → Species.Phase → ℝ} {T η γ R : ℝ}
    {y : ℕ → ℝ} {α : ℕ → Fin 6 → ℝ}

theorem Pair.flat (h : a.Pair X Y) (s : ℝ) (z : Species.Phase) (i : z.2.1 ∈ a.lost) :
    Bath.AngleTest.lap (fun p => X s (z.1,z.2.1,p)) z.2.2 = 0 := by
  have e := lap_power (fun p => X s (z.1,z.2.1,p)) z.2.2 0 0
    (X s (z.1,z.2.1,z.2.2)) fun u v => by
      rw [pow_zero,mul_one,h.radial _ i s z.1 _ _ v]
  simpa [lower,eigen] using e

theorem Pair.generator_eq (h : a.Pair X Y) {y₀ : ℝ} {g : Fin 6 → ℝ} (p : 0 < y₀)
    (u : ∀ i ∈ a.lost, 0 < g i) (s : ℝ) :
    y₀⁻¹ • generator g (a.shifted X Y y₀ g s) =
      generator a.k (X s) + generator 1 (Y s) + Rates.scale (a.error y₀ g) (generator 1 (X s)) := by
  funext z
  simp only [generator,shifted,Rates.scale,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply]
  rw [lap_add' (h.lead.fiber s z.1 z.2.1)
    ((h.aux.fiber s z.1 z.2.1).mul contDiff_const),lap_constant_mul]
  by_cases j : z.2.1 ∈ a.lost
  · have d := u _ j
    rw [h.flat _ z j,factor,ite_eq_left j]
    field_simp
    ring
  have k : Bath.AngleTest.lap (fun p => Y s (z.1,z.2.1,p)) z.2.2 = 0 := by
    simp [h.off _ j,Bath.AngleTest.lap,Bath.AngleTest.curve,Function.comp_def]
  rw [k,error,ite_eq_right j]
  ring

theorem Pair.time (h : a.Pair X Y) (y₀ : ℝ) (g : Fin 6 → ℝ) (s : ℝ) :
    timeDer (a.shifted X Y y₀ g) s = timeDer X s + Rates.scale (a.factor y₀ g) (timeDer Y s) := by
  funext z
  simp only [timeDer,shifted,Rates.scale,Pi.add_apply]
  rw [deriv_fun_add ((h.lead.time z).differentiable (by simp) s)
    (((h.aux.time z).differentiable (by simp) s).mul_const _),deriv_mul_const_field]

theorem Pair.difference (h : a.Pair X Y) {y₀ : ℝ} {g : Fin 6 → ℝ} (p : 0 < y₀)
    (u : ∀ i ∈ a.lost, 0 < g i) (s δ : ℝ) (f : Species.Phase → ℝ) :
    let V := a.shifted X Y y₀ g
    f - forced V s + (y₀⁻¹ • jump (Mixed.clock g) δ (V s) - lap (V s)) =
      (f - a.rhs X Y s) + Rates.scale (a.error y₀ g) (generator 1 (X s)) -
      Rates.scale (a.factor y₀ g) (timeDer Y s) +
      (y₀⁻¹ • jump (Mixed.clock g) δ (V s) - y₀⁻¹ • generator g (V s)) := by
  intro V
  rw [show forced V s = timeDer V s - lap (V s) by rfl,
    show a.rhs X Y s = timeDer X s - generator a.k (X s) - generator 1 (Y s) by rfl]
  unfold V
  rw [h.generator_eq p u,h.time]
  abel

theorem Pair.advect (h : a.Pair X Y) (y₀ : ℝ) (g : Fin 6 → ℝ) (s q : ℝ) (D H : Space → Space) :
    Angular.advect q D H (a.shifted X Y y₀ g s) =
      Angular.advect q D H (X s) + Rates.scale (a.factor y₀ g) (Angular.advect q D H (Y s)) := by
  funext z
  have i := ((h.lead.test s).smooth z.2.1).differentiable (by simp) (z.1,z.2.2)
  have j := ((h.aux.test s).smooth z.2.1).differentiable (by simp) (z.1,z.2.2)
  have k : Angular.slot (a.shifted X Y y₀ g s) z.2.1 = Angular.slot (X s) z.2.1 +
      a.factor y₀ g z.2.1 • Angular.slot (Y s) z.2.1 := by
    funext v
    simp only [Angular.slot,shifted,Rates.scale,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [Angular.advect,Angular.derivative,k,fderiv_add i (j.const_smul _),fderiv_const_smul j]
  rw [Pi.add_apply,Rates.scale,mul_comm]
  rfl

theorem Path.jump (h : a.Path R y α) (j : a.Pair X Y) {f : ℝ → PhaseHilbert}
    (b : ∀ u ∈ Icc (0:ℝ) T, Angular.Bound (⇑(f u) - a.rhs X Y u) η)
    (p : 0 < η) :
    ∀ᶠ n in atTop, ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ r ∈ Icc (0:ℝ) T,
      let V := a.shifted X Y (y n) (α n) r
      Angular.Bound (⇑(f r) - forced (a.shifted X Y (y n) (α n)) r +
        ((y n)⁻¹ • Angular.jump (Mixed.clock (α n)) δ V - lap V)) (2*η) := by
  obtain ⟨A,_,g⟩ := generator_bounded j.lead.toProfile T
  obtain ⟨B,_,d⟩ := Rates.bounded (time_profile j.aux) T
  have v : 0 < η/3 := by positivity
  filter_upwards [scale_small g h.error_small v,scale_small d h.factor_small v,
    h.high.eventually (eventually_gt_atTop 0),h.active] with n w k u l
  filter_upwards [generator_scaled (j.shift_profile (y n) (α n)) T u (h.pos n) v] with δ c s m
  dsimp only
  rw [j.difference u l]
  exact ((((b s m).add (w s m)).sub (k s m)).add (c s m)).mono (le_of_eq (by ring))

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
