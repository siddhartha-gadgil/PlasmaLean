/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableAccurate

/-! # First-contact inequality for position-weighted tests -/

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
open Gross Gross.Tree Gross.Transition
namespace Maximal.Spatial
open Orbit.Magnetic
variable {W D A : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}
    {T : Set ℝ} {δ a b t ε : ℝ}
variable {u v : Gross.Transition.Jet Gross.Tree.Kinetic.State} {r c : ℝ}
variable {g : Gross.Tree.Kinetic.State → ℝ} {φ ψ : Space → ℝ}

theorem shift_up (d : Cuts.Regular D) (h : u ∈ wide y i) :
    ∃ C ≥ (0:ℝ), ∃ G : Gross.Tree.Kinetic.State → ℝ, Integrable G (occupied D y i 0 10) ∧
      ∀ ε > (0:ℝ), ∃ v ∈ tests y i, ∀ s ∈ chamber D y i 0 10,
        u.1 s ≤ v.1 s ∧ v.1 s ≤ u.1 s + 2*ε*C ∧
        max (v.2.1 s) 0 ≤ max (u.2.1 s) 0 + ε*G s := by
  obtain ⟨C,p,G,j,m⟩ := accurate d h
  refine ⟨C,p,G,j,?_⟩
  intro ε e
  obtain ⟨w,f,l⟩ := m ε e
  refine ⟨_,(tests y i).add_mem f ((tests y i).smul_mem (ε*C) (Kinetic.closed y i).one),?_⟩
  intro s z
  obtain ⟨a,b⟩ := l s z
  change u.1 s ≤ w.1 s+ε*C*1 ∧ w.1 s+ε*C*1 ≤ u.1 s+2*ε*C ∧
    max (w.2.1 s+ε*C*0) 0 ≤ _
  rw [mul_one,mul_zero,add_zero]
  rcases abs_le.mp a with ⟨x,y⟩
  exact ⟨by linarith only [x],by linarith only [y],max_le
    (by linarith only [(le_abs_self _).trans b,le_max_left (u.2.1 s) 0])
    (add_nonneg (le_max_right _ _) ((abs_nonneg _).trans b))⟩

theorem close {x y z : ℝ} (h : ∀ ε > (0:ℝ), x ≤ y + ε*z) : x ≤ y := by
  have l := (tendsto_const_nhds (x:=y)).add
    ((tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).mul_const z)
  rw [zero_mul,add_zero] at l
  refine ge_of_tendsto l ?_
  filter_upwards [self_mem_nhdsWithin] with ε (p : 0 < ε)
  exact h ε p


theorem inequality (d : Cuts.Regular D) (p : Gross.Tree.Kinetic.Process D y i P)
    (a : u ∈ wide y i) (n : ∀ x ∈ chamber D y i 0 10, 0 ≤ u.1 x) (pr : 0 < r) :
    P.real (hit u.1 r) * r ≤ (∫ s, u.1 s ∂incoming D y i 0 10) +
      ∫ s, max (u.2.1 s) 0 ∂occupied D y i 0 10 := by
  have := p.finite
  have := incoming_finite d y i 0 10
  obtain ⟨C,_,G,J,m⟩ := shift_up d a
  apply close (z:=2*C*(incoming D y i 0 10).real univ + ∫ s, G s ∂occupied D y i 0 10)
  intro ε e
  obtain ⟨w,h,b⟩ := m ε e
  have k := Maximal.inequality d p h (fun s i => (n s i).trans (b s i).1) pr
  have j : P.real (hit u.1 r) ≤ P.real (hit w.1 r) := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [p.histories] with z o v
    obtain ⟨t,m,x⟩ := v
    exact ⟨t,m,x.trans (b _ (o.2.2.2.2.2.1 t m.2)).1⟩
  refine (mul_le_mul_of_nonneg_right j pr.le).trans (k.trans ?_)
  have cp := Gross.Tree.Kinetic.compact d y i 0 10
  have s := incoming_inside d y i (by norm_num : (0:ℝ) ≤ 10)
  have f : Integrable u.1 (incoming D y i 0 10) :=
    compact_int cp s (regularity d a).1
  have h₁ := integral_mono_ae (compact_int cp s (Maximal.regularity d h).1)
    (f.add (integrable_const (2*ε*C))) (s.mono fun x i => (b x i).2.1)
  have j := (regularity d a).2.2.pos_part
  have l := J.const_mul ε
  have h₂ := integral_mono_ae (Maximal.regularity d h).2.2.pos_part (j.add l)
    ((occupied_inside d y i 0 10).mono fun x i => (b x i).2.2)
  simp only [Pi.add_apply] at h₁ h₂
  rw [integral_add f (integrable_const _),integral_const,smul_eq_mul] at h₁
  rw [integral_add j l,integral_const_mul] at h₂
  linarith only [h₁,h₂]

end Maximal.Spatial

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
