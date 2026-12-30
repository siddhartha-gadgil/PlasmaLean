/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedTracked

/-! # Measurement with a pointwise representative on protected open sets -/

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

/-- Uniform field bounds in SI units, and pointwise agreement, including
on the marked tori, where an almost everywhere equality would not suffice. -/
structure ExactFields (r : Measurement d) (K : ℝ) : Prop where
  nonneg : 0 ≤ K
  bound : ∀ t a, ‖r.system.E t a‖ ≤ ‖electricUnit ε‖ * K ∧
    ‖r.system.B t a‖ ≤ ‖magneticUnit ε‖ * K
  fixed : ∀ t a, t = 0 ∨ Spatial.back a ∈ shield v W w Λ →
    r.system.E t a = 0 ∧
      r.system.B t a = magneticUnit ε • LaunchStress.magnetic v w Λ (Spatial.back a)

theorem exact_fields {G D : ℝ} (d : BalancedPulse b W S w Λ L F hi rate)
    (p : d.evolution.Traced z)
    (o : Observed (Dilation.back (SI.light*Λ) ⁻¹' v.W)
      (field v d.width d.length) (v.H ∘ Dilation.back Λ) d.evolution.J K)
    (ho : o.Every) (f : Spatial.Profiles v.a.p b.P z (b.P.A+10*b.N) G D)
    (pd : 0 < D) (sd : Sample.Singular D rate)
    (eq : ∀ t a, t = 0 ∨ a ∈ shield v W w Λ →
      o.E t a = 0 ∧ o.B t a = LaunchStress.magnetic v w Λ a) :
    ∃ r : Measurement d, r.cells = z ∧ ExactFields r K := by
  let σ := system o f pd sd p
  have e (t a) : σ.E t a = electricUnit ε • o.E t (Spatial.back a) := rfl
  have m (t a) : σ.B t a = magneticUnit ε • o.B t (Spatial.back a) := rfl
  have h : ∀ t ∈ Icc (0:ℝ) 10, ∀ᵐ x ∂volume, Dilation.back (SI.light*Λ) x ∈ v.W →
      let Y := forced (field v d.width d.length) (fun s => -d.evolution.J s) t (Spatial.back x)
      σ.E t x = electricUnit ε • readE Y ∧
      σ.B t x = magneticUnit ε • (readB Y + v.H (Dilation.back (SI.light*Λ) x)) := by
    intro t ht
    have q : QuasiMeasurePreserving Spatial.back volume volume :=
      Measure.quasiMeasurePreserving_smul volume (inv_ne_zero light_pos.ne')
    filter_upwards [q.ae (ho t ht)] with x k hx
    have a : Spatial.back x ∈ meterSet (Dilation.back (SI.light*Λ) ⁻¹' v.W) := by
      change Dilation.back _ (SI.light • SI.light⁻¹ • x) ∈ v.W
      rwa [smul_inv_smul₀ light_pos.ne']
    obtain ⟨i,j⟩ := k a
    dsimp only
    rw [e,m,i,j,Function.comp_apply,CompleteRun.scale_back]
    exact ⟨rfl,rfl⟩
  let r : Measurement d := ⟨z,p,σ,Spatial.thermal o f pd sd p,fun _ => rfl,
    ⟨K,o,ho,e,m⟩,h⟩
  refine ⟨r,rfl,o.nonneg,?_,?_⟩
  · intro t a
    change ‖σ.E t a‖ ≤ _ ∧ ‖σ.B t a‖ ≤ _
    rw [e,m,norm_smul,norm_smul]
    exact ⟨mul_le_mul_of_nonneg_left (o.bound _ _).1 (norm_nonneg _),
      mul_le_mul_of_nonneg_left (o.bound _ _).2 (norm_nonneg _)⟩
  intro t a q
  obtain ⟨i,j⟩ := eq _ _ q
  change σ.E t a = _ ∧ σ.B t a = _
  rw [e,m,i,j,smul_zero]
  exact ⟨rfl,rfl⟩

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
