/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedObserved
public import PlasmaLean.Design.CircularMovingGraphRelOperationCertified

/-! # All-time SI observations of the smooth kinetic pulse -/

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


/-- The same solution supplies the simultaneous phase-density traces,
the SI thermal equations and the fields at every time. -/
structure Measurement (d : BalancedPulse b W S w Λ L F hi rate) where
  cells : ℝ → Space → Cell
  traces : d.evolution.Traced cells
  system : SI.System (Dilation.back (SI.light*Λ) ⁻¹' v.W)
  thermal : Spatial.Thermal system v.a.p b.P cells
  rate_eq : ∀ i, system.ν i = rate i.castSucc.castSucc
  witness : ∃ K : ℝ, ∃ o : Observed (Dilation.back (SI.light*Λ) ⁻¹' v.W)
      (field v d.width d.length) (v.H ∘ Dilation.back Λ) d.evolution.J K,
    o.Every ∧ (∀ t x, system.E t x = electricUnit ε • o.E t (Spatial.back x)) ∧
      ∀ t x, system.B t x = magneticUnit ε • o.B t (Spatial.back x)
  fields : ∀ t ∈ Icc (0:ℝ) 10, ∀ᵐ x ∂volume, Dilation.back (SI.light*Λ) x ∈ v.W →
    let Y := forced (field v d.width d.length) (fun s => -d.evolution.J s) t (Spatial.back x)
    system.E t x = electricUnit ε • readE Y ∧
    system.B t x = magneticUnit ε • (readB Y + v.H (Dilation.back (SI.light*Λ) x))

theorem measurement {G D K : ℝ} {z : ℝ → Space → Cell}
    (d : BalancedPulse b W S w Λ L F hi rate)
    (p : d.evolution.Traced z)
    (o : Observed (Dilation.back (SI.light*Λ) ⁻¹' v.W)
      (field v d.width d.length) (v.H ∘ Dilation.back Λ) d.evolution.J K)
    (ho : o.Every) (f : Spatial.Profiles v.a.p b.P z (b.P.A+10*b.N) G D)
    (pd : 0 < D) (sd : Sample.Singular D rate) :
    ∃ j : Measurement d, j.cells = z := by
  have h : ∀ t ∈ Icc (0:ℝ) 10, ∀ᵐ x ∂volume, Dilation.back (SI.light*Λ) x ∈ v.W →
      let Y := forced (field v d.width d.length) (fun s => -d.evolution.J s) t (Spatial.back x)
      (system o f pd sd p).E t x = electricUnit ε • readE Y ∧
      (system o f pd sd p).B t x = magneticUnit ε • (readB Y + v.H (Dilation.back (SI.light*Λ) x)) := by
    intro t ht
    have m : QuasiMeasurePreserving Spatial.back volume volume :=
      Measure.quasiMeasurePreserving_smul volume (inv_ne_zero light_pos.ne')
    filter_upwards [m.ae (ho t ht)] with x h hx
    have a : Spatial.back x ∈ meterSet (Dilation.back (SI.light*Λ) ⁻¹' v.W) := by
      change Dilation.back _ (SI.light • SI.light⁻¹ • x) ∈ v.W
      rwa [smul_inv_smul₀ light_pos.ne']
    obtain ⟨e,b⟩ := h a
    dsimp only
    rw [system_E,system_B,e,b,Function.comp_apply,CompleteRun.scale_back]
    exact ⟨rfl,rfl⟩
  exact ⟨⟨z,p,system o f pd sd p,Spatial.thermal o f pd sd p,fun _ => rfl,
    ⟨K,o,ho,system_E o f pd sd p,system_B o f pd sd p⟩,h⟩,rfl⟩

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
