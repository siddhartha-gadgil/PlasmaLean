/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumEndpoint

/-! # Linear-in-time suppression for fast tritium -/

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
open _root_.PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Relaxation Conduction.Transit.Heat Sample Transport Rel.Average
open Rel.Transfer Rel.Kernel.Local.Reaction
variable {a h g : Space → ℝ} {i : Fin 6}

variable {β' : Fin 6 → ℝ} {dd : BalancedPulse b W S w Λ L F hi (fun i z => β' i/z^3)}
  {r : Measurement dc} {r' : Measurement dd} {U : Set Space} {H : Species.Phase → ℝ}

variable {G G' : Space → Space → ℝ} {C R : ℝ}

variable {σ : ℝ}

variable {θ : ℝ → Fin 6 → ℝ}
    {device : ∀ t : ℝ, BalancedPulse b W S w Λ L F hi (fun i z => θ t i/z^3)}

/-- The vanishing tritium dipole improves suppression by one power of time.
The interval and the constant are uniform in all six scattering rates. -/
theorem flux_linear (d₀ : BalancedPulse b W S w Λ L F hi rate)
    (r₀ : Measurement d₀) (ca : ContDiff ℝ ∞ a) (ka : HasCompactSupport a) (E : Space) :
    ∃ σ ∈ Ioc (0:ℝ) 1, ∃ B ≥ (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ d : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3), ∀ r : Measurement d,
    ∀ t ∈ Icc (0:ℝ) σ, α 1 * ‖totalFlux r 1 a E t‖ ≤ B*t := by
  obtain ⟨σ,p,K,k,b₀⟩ := cube_linear d₀ ca ka E
  let i : Fin 6 := 1
  let h := cube L i E
  let g := velocity L i E
  have ch := cube_smooth L i E
  have kh := cube_compact L i E
  have cg := velocity_smooth L i E
  have kg := velocity_compact L i E
  have h₀ := cube_image L i E
  obtain ⟨F,f,y⟩ := motion_bound d₀ r₀ ca ka ch kh i
  obtain ⟨Q,q,z⟩ := source_bound d₀ r₀ ca ka ch kh
  refine ⟨σ,p,K+(Q+F),by positivity,?_⟩
  intro α pos d r t u
  rw [totalFlux,← velocity_eq]
  have ht : t ∈ Icc (0:ℝ) 10 := ⟨u.1,u.2.trans (p.2.trans (by norm_num))⟩
  let I := change r i a h
  let Y := fun s => α i * Relaxation.moment i a g r.cells s
  obtain ⟨j,v⟩ := weak r pos i ca ka ch kh
  have i₁ : IntegrableOn I (Ioc 0 t) := j.mono_set (Ioc_subset_Ioc_right ht.2)
  have i₂ : IntegrableOn Y (Ioc 0 t) :=
    (((moment_cont r pos i ca ka (cg.of_le (by simp)) kg).integrableOn_compact isCompact_Icc).mono_set
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))).const_mul _
  have b₁ : ‖∫ s in Ioc 0 t, I s‖ ≤ K*t := by
    have m := v 0 (by simp)
    rw [Ioc_self,setIntegral_empty,add_zero] at m
    have l := v t ht
    rw [← m] at l
    rw [show (∫ s in Ioc 0 t, I s) = _ from (sub_eq_of_eq_add' l).symm]
    have z := b₀ α pos d r 0 ⟨le_rfl,p.1.le⟩
    rw [mul_zero] at z
    simpa only [add_zero] using (norm_sub_le ..).trans
      (add_le_add (b₀ α pos d r t u) z)
  have b₂ : ‖∫ s in Ioc 0 t, I s - Y s‖ ≤ t*(Q+F) := by
    refine (norm_integral_le_of_norm_le
      (integrableOn_const (C:=Q+F) measure_Ioc_lt_top.ne) ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have j : s ∈ Icc (0:ℝ) 10 := ⟨hs.1.le,hs.2.trans ht.2⟩
      unfold I Y
      rw [h₀.equation r j,← add_assoc,add_sub_cancel_right]
      exact (norm_add_le _ _).trans (add_le_add (z r i s j) (y r s j))
    rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le ht.1,sub_zero]
  rw [integral_sub i₁ i₂] at b₂
  rw [← Real.norm_of_nonneg (pos i),← norm_mul,← integral_const_mul]
  change ‖∫ s in Ioc 0 t, Y s‖ ≤ _
  rw [add_mul,mul_comm (Q+F)]
  simpa only [sub_sub_cancel] using (norm_sub_le ..).trans (add_le_add b₁ b₂)

end Tritium
end Onset


end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
