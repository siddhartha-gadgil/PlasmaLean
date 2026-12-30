/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedMaximalMajorant

/-! # An integrable error bound for a smooth scalar barrier -/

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

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic
open MeasureTheory.Measure
namespace Maximal
variable {W D A : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}
    {T : Set ℝ} {δ a b t : ℝ}

open Gross.Tree Gross.Transition
variable {u : Gross.Transition.Jet Gross.Tree.Kinetic.State} {r c : ℝ}

variable {g : Gross.Tree.Kinetic.State → ℝ}

variable {ψ : ℝ → ℝ} {L ε : ℝ}
open Polynomial

theorem approx_bound (d : Cuts.Regular D) (p : Gross.Tree.Kinetic.Process D y i P)
    (a : u ∈ tests y i) (c : ContDiff ℝ 2 ψ)
    (n : ∀ s ∈ chamber D y i 0 10, 0 ≤ ψ (u.1 s)) (pr : 0 < r) (e : 0 < ε) :
    P.real (hit (ψ ∘ u.1) r) * r ≤
      ((∫ s, ψ (u.1 s) ∂incoming D y i 0 10) +
        ∫ s, max (chain y i u ψ s) 0 ∂occupied D y i 0 10) +
        ε * (2 * (incoming D y i 0 10).real univ +
          ∫ s, variation y i u s ∂occupied D y i 0 10) := by
  have := p.finite
  have := incoming_finite d y i 0 10
  obtain ⟨w,h,b⟩ := majorant d a c e
  have k := inequality d p h (fun s i => (n s i).trans (b s i).1) pr
  have j : P.real (hit (ψ ∘ u.1) r) ≤ P.real (hit w.1 r) := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [p.histories] with z o v
    obtain ⟨t,m,x⟩ := v
    exact ⟨t,m,x.trans (b _ (o.2.2.2.2.2.1 t m.2)).1⟩
  refine (mul_le_mul_of_nonneg_right j pr.le).trans (k.trans ?_)
  have cp := Gross.Tree.Kinetic.compact d y i 0 10
  have s := incoming_inside d y i (by norm_num : (0:ℝ) ≤ 10)
  have f : Integrable (fun s => ψ (u.1 s)) (incoming D y i 0 10) :=
    compact_int cp s (c.continuous.comp (regularity d a).1)
  have h₁ := integral_mono_ae (compact_int cp s (regularity d h).1)
    (f.add (integrable_const (2*ε))) (s.mono fun x i => (b x i).2.1)
  have j := (chain_integrable d a c).pos_part
  have l := (variation_integrable d a).const_mul ε
  have h₂ := integral_mono_ae (regularity d h).2.2.pos_part (j.add l)
    ((occupied_inside d y i 0 10).mono fun x i => (b x i).2.2)
  simp only [Pi.add_apply] at h₁ h₂
  rw [integral_add f (integrable_const _),integral_const,smul_eq_mul] at h₁
  rw [integral_add j l,integral_const_mul] at h₂
  linarith only [h₁,h₂]

end Maximal

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
