/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumMotion
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumMode

/-! # Suppression of the time-integrated dipole moment of a fast species -/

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


namespace Tritium
open Relaxation Conduction.Transit.Heat Sample Transport Rel.Average
open Rel.Transfer Rel.Kernel.Local.Reaction
variable {a h g : Space → ℝ} {i : Fin 6}

theorem moment_cont (r : Measurement dc) (pos : ∀ j, 0 ≤ α j) (i : Fin 6)
    (ca : ContDiff ℝ ∞ a) (ka : HasCompactSupport a)
    (ch : ContDiff ℝ 2 h) (kh : HasCompactSupport h) :
    ContinuousOn (Relaxation.moment i a h r.cells) (Icc 0 10) := by
  obtain ⟨j,z⟩ := weak r pos i ca ka ch kh
  have p : (0:ℝ) ≤ 10 := by norm_num
  have g := intervalIntegral.continuousOn_primitive_interval'
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le p).mpr j) left_mem_uIcc
  rw [uIcc_of_le p] at g
  refine (continuousOn_const (c:=initialMoment (trial i a h) dc.profile.data.total) |>.add g).congr ?_
  intro v hv
  rw [z v hv]
  simp only [Pi.add_apply,intervalIntegral.integral_of_le hv.1]

theorem Image.suppression (h₀ : Image h g)
    (d₀ : BalancedPulse b W S w Λ L F hi rate) (r₀ : Measurement d₀) (i : Fin 6)
    (ca : ContDiff ℝ ∞ a) (ka : HasCompactSupport a)
    (ch : ContDiff ℝ 2 h) (kh : HasCompactSupport h)
    (cg : ContDiff ℝ ∞ g) (kg : HasCompactSupport g) :
    ∃ B ≥ (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ d : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3), ∀ r : Measurement d,
    ∀ t ∈ Icc (0:ℝ) 10,
      α i * ‖∫ s in Ioc 0 t, Relaxation.moment i a g r.cells s‖ ≤ B := by
  obtain ⟨K,k,b₀⟩ := moment_bound (W:=W) (S:=S) (hi:=hi) (w:=w) (Λ:=Λ) (L:=L) b ca ka ch kh
  obtain ⟨F,f,y⟩ := motion_bound d₀ r₀ ca ka ch kh i
  obtain ⟨Q,q,z⟩ := source_bound d₀ r₀ ca ka ch kh
  refine ⟨K+K+10*(Q+F),by positivity,?_⟩
  intro α pos d r t ht
  let I := change r i a h
  let Y := fun s => α i * Relaxation.moment i a g r.cells s
  obtain ⟨j,v⟩ := weak r pos i ca ka ch kh
  have i₁ : IntegrableOn I (Ioc 0 t) := j.mono_set (Ioc_subset_Ioc_right ht.2)
  have i₂ : IntegrableOn Y (Ioc 0 t) :=
    (((moment_cont r pos i ca ka (cg.of_le (by simp)) kg).integrableOn_compact isCompact_Icc).mono_set
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))).const_mul _
  have b₁ : ‖∫ s in Ioc 0 t, I s‖ ≤ K+K := by
    have m := v 0 (by simp)
    rw [Ioc_self,setIntegral_empty,add_zero] at m
    have l := v t ht
    rw [← m] at l
    rw [show (∫ s in Ioc 0 t, I s) = _ from (sub_eq_of_eq_add' l).symm]
    exact (norm_sub_le ..).trans (add_le_add (b₀ r t i) (b₀ r 0 i))
  have b₂ : ‖∫ s in Ioc 0 t, I s - Y s‖ ≤ 10*(Q+F) := by
    refine (norm_integral_le_of_norm_le
      (integrableOn_const (C:=Q+F) measure_Ioc_lt_top.ne) ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have j : s ∈ Icc (0:ℝ) 10 := ⟨hs.1.le,hs.2.trans ht.2⟩
      unfold I Y
      rw [h₀.equation r j,← add_assoc,add_sub_cancel_right]
      exact (norm_add_le _ _).trans (add_le_add (z r i s j) (y r s j))
    rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le ht.1,sub_zero]
    exact mul_le_mul_of_nonneg_right ht.2 (by positivity)
  rw [integral_sub i₁ i₂] at b₂
  rw [← Real.norm_of_nonneg (pos i),← norm_mul,← integral_const_mul]
  change ‖∫ s in Ioc 0 t, Y s‖ ≤ _
  simpa only [sub_sub_cancel] using (norm_sub_le ..).trans (add_le_add b₁ b₂)

/-- The estimate controls the signed time integral on every initial
interval. The constant is independent of all six scattering rates. -/
theorem dipole_suppression (d₀ : BalancedPulse b W S w Λ L F hi rate) (r₀ : Measurement d₀)
    (P : Relaxation.Window) (i : Fin 6) (E : Space)
    (ca : ContDiff ℝ ∞ a) (ka : HasCompactSupport a) :
    ∃ B ≥ (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ d : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3), ∀ r : Measurement d,
    ∀ t ∈ Icc (0:ℝ) 10,
      α i * ‖∫ s in Ioc 0 t,
        Relaxation.moment i a (P.component 0 (masses i) E) r.cells s‖ ≤ B :=
  (inverse_image P i E).suppression d₀ r₀ i ca ka ((inverse_smooth P i E).of_le (by simp))
    (inverse_compact P i E) (P.component_smooth 0 (masses_pos i) E) (P.component_compact _ _ _)

end Tritium
end Onset


end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
