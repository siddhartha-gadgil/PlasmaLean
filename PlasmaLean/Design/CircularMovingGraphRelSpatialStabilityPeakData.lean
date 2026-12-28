/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakPreset

/-! # Common feedback and source bounds before the winding choice -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift growth reach)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}


open Pulse
variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₀ C₁ : ℝ}


namespace Stability.Peak


/-- A launch box wide enough for every relative neutral perturbation up
to size one, with simultaneous source budgets for all radial sensors. -/
theorem preset (x : Rel.Kernel.Zone a c 1) (y : Rel.Kernel.Zone a c 0.9) :
    ∃ (P : Parameters) (P₀ N Q : ℝ), Preset x y P P₀ N Q := by
  obtain ⟨M,P₀,h⟩ := Mild.Column.shared x y
  let P : Parameters := ⟨c,0.01,2*M,x.fit,by norm_num,mul_nonneg (by norm_num) h.start.le⟩
  have hp : 0 < P.A := mul_pos (by norm_num) h.start
  have half : P.A/2 = M := by change 2*M/2 = M; ring
  obtain ⟨n,hn,bx⟩ := Rel.Kernel.Local.Reaction.shifted_box P
  let N := n + growth a.p P
  have nn : 0 ≤ N := add_nonneg hn (Sensors.growth_nonneg a.p P)
  refine ⟨P,P₀,N,P₀,⟨by rwa [half],rfl,rfl,nn,le_rfl,?_⟩⟩
  intro e F g d
  let s := Sensors.radial (P.A+10*N) d F g
  obtain ⟨_,_,⟨i⟩⟩ := reaction_term P (s.theta a.p) e
  let i' : SourceTerm (charges e) P.loss n 215000 (reaction P (s.theta a.p)) := {
    i with
    growth := hn
    box := fun t _ _ hu => bx (Or.inl rfl) (s.theta a.p) le_rfl t hu
    reach := fun t r hr u hu => Rel.Kernel.Local.Reaction.shifted_radius P u
      (Or.inl rfl) (s.theta a.p) P.loss t r hr hu }
  exact ⟨(i'.add (s.term a.p P e)).source hp 10 h.reach⟩

end Stability.Peak
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
