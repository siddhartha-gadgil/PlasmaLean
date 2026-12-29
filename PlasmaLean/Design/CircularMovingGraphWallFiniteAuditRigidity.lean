/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteAuditZero

/-! # Equality classification in the graph chart -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Audit
open FiniteLift WallVacuum

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {V X Y Z : Space → Space} {f g : Label}

variable {γ h L : ℝ}

variable {T S Φ : Space ≃ₜ Space}

/-- Identity of the two surface positions, the chart and all five L² or L¹ data. -/
structure Unchanged (r : Trial v W γ) (f g : Label) (V : Space → Space)
    (Φ : Space ≃ₜ Space) : Prop where
  inner : f = 0
  outer : g = 0
  disp : V = 0
  chart : Φ = Homeomorph.refl _
  coreField : r.X =ᵐ[volume.restrict (core v.R v.z)] 0
  shellField : r.Y =ᵐ[volume.restrict (core v.S v.w \ core v.R v.z)] 0
  gapField : r.Z =ᵐ[volume.restrict (W \ core v.S v.w)] 0
  coreDensity : r.n =ᵐ[volume.restrict (core v.R v.z)] (fun _ => 1)
  shellDensity : r.m =ᵐ[volume.restrict (core v.S v.w \ core v.R v.z)] (fun _ => 1)

/-- Splitting the magnetic and thermal costs into nonnegative terms gives
all five equality conditions when the chart is the identity. -/
theorem rest (u : WallData v H μ p q b i o U J D W Ψ C)
    (pm : 0 < μ) (pp : 0 < p) (qq : 0 < q) (r : Trial v W γ) (pg : 1 < γ)
    (en : r.field H 0 ≤ 0) (th : r.internal 0 μ p q ≤ 0) :
    Unchanged r 0 0 0 (Homeomorph.refl _) := by
  simp only [Trial.field,magnetic,response_zero] at en
  have n (D : Set Space) (X : Space → Space) : 0 ≤ Load.energy D X :=
    integral_nonneg (fun _ => sq_nonneg _)
  have a := n (core v.R v.z) r.X
  have b := n (core v.S v.w \ core v.R v.z) r.Y
  have c := n (W \ core v.S v.w) r.Z
  have j (x : Space) : 0 < pathJac 0 1 x := by
    have d : (ContinuousLinearMap.id ℝ Space).det = 1 := LinearMap.det_id
    simp [pathJac,d]
  have i₁ := compression_pos r.coreMass j pg (mul_pos pm pp).le
  have i₂ := compression_pos r.shellMass j pg (mul_pos pm qq).le
  unfold Trial.internal at th
  exact ⟨rfl,rfl,rfl,rfl,energy_zero r.inner.mem (by linarith only [en,b,c]),
    energy_zero r.middle.mem (by linarith only [en,a,c]),
    energy_zero r.outer.mem (by linarith only [en,a,b]),
    mass_zero (inner_side v) r.coreMass (mul_pos pm pp) pg (by linarith only [th,i₂]),
    mass_zero (middle_side u) r.shellMass (mul_pos pm qq) pg (by linarith only [th,i₁])⟩

/-- Equality forces both heights to vanish via the trace bound. Only the
zero-label case of the lift is used to identify the reference chart. -/
theorem rigid (u : WallData v H μ p q b i o U J D W Ψ C)
    (pm : 0 < μ) (pp : 0 < p) (qq : 0 < q)
    (hf : FiniteLift.Regular f) (hg : FiniteLift.Regular g)
    (w : Motion i o Ψ W f g V Φ) (z : f = 0 → g = 0 → V = 0)
    (hb : TrialBound v H V μ p q W f g i o C)
    (r : Trial v W γ) (pg : 1 < γ) (e : r.changeEnergy H V μ p q ≤ 0) :
    Unchanged r f g V Φ := by
  obtain ⟨n,t,h,b⟩ := hb γ pg r
  have a := add_nonneg (weightedRow_nonneg i f) (weightedRow_nonneg o g)
  have m : r.field H V ≤ 0 := by linarith only [a,t,b,e]
  have k : r.internal V μ p q ≤ 0 := by linarith only [a,n,b,e]
  have l := h.trans (mul_nonpos_of_nonneg_of_nonpos u.pos.le m)
  have fz := trace_zero hf ((le_add_of_nonneg_right (o.loadHalf_nonneg g)).trans l)
  have gz := trace_zero hg ((le_add_of_nonneg_left (i.loadHalf_nonneg f)).trans l)
  have vz := z fz gz
  have ez : Φ = Homeomorph.refl _ := by
    ext1 x
    simp only [w.map.chart,vz,Pi.zero_apply,add_zero,Homeomorph.refl_apply,id_eq]
  rw [fz,gz,vz,ez]
  rw [vz] at m k
  exact rest u pm pp qq r pg m k

end Audit
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
