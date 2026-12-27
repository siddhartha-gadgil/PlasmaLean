/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallApprox

/-! # Local side fields in the two shape derivatives -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
variable {B V : Space → Space} {x : Space}

variable {D Ω : Set Space} {p : ℝ}

theorem approximate_first (md : MeasurableSet D) (cv : ContDiff ℝ 1 V)
    (cb : ContDiff ℝ 1 B) (p : ℝ) (curl : ∀ x ∈ D, fieldCurl B x = 0)
    (div : ∀ x ∈ D, fieldDiv B x = 0) :
    Approximates D V (stress V B p) (∫ x in D, first V B p x) := by
  refine ⟨fun _ => stress V B p,fun _ => ⟨stress_smooth cv cb p,?_⟩,?_,fun _ _ _ _ =>
    tendsto_const_nhds⟩
  · apply closure_mono
    intro y h e
    exact h (by simp [stress,show V y = 0 from e])
  have e := setIntegral_congr_fun (μ := volume) md
    (show EqOn (fieldDiv (stress V B p)) (first V B p) D from
      fun y hy => stress_div cv cb p (curl y hy) (div y hy))
  rw [← e]
  exact tendsto_const_nhds

theorem Approximates.congr {X Y : Space → Space} {m : ℝ} (a : Approximates D V X m)
    (h : EqOn X Y (closure D)) : Approximates D V Y m := by
  obtain ⟨Z,c,t,lim⟩ := a
  refine ⟨Z,c,t,?_⟩
  intro Ψ i reg inc
  have e : movedFlux Ψ i X = movedFlux Ψ i Y := by
    apply integral_congr_ae
    filter_upwards with q
    rw [reg.flux_eq,reg.flux_eq,h (inc q)]
  rw [← e]
  exact lim Ψ i reg inc

theorem local_variations (cp : IsCompact (closure D)) (md : MeasurableSet D)
    (cv : ContDiff ℝ 2 V) (kv : HasCompactSupport V)
    (op : IsOpen Ω) (sub : closure D ⊆ Ω) (cb : ContDiffOn ℝ 1 B Ω)
    (curl : ∀ x ∈ D, fieldCurl B x = 0) (div : ∀ x ∈ D, fieldDiv B x = 0) (p : ℝ) :
    Approximates D V (stress V B p) (∫ x in D, first V B p x) ∧
    Approximates D V (endFlux V B p) ((∫ x in D, second V B p x) - Load.energy D (frozen V B)) := by
  obtain ⟨Z,c,_,e⟩ := cut_regular cp op sub (by norm_num) cb
  have z (x) (hx : x ∈ D) := (e x (subset_closure hx)).self_of_nhds
  have a (x) (hx : x ∈ D) : fieldCurl Z x = 0 := by
    rw [fieldCurl,(e x (subset_closure hx)).fderiv_eq]
    exact curl x hx
  have b (x) (hx : x ∈ D) : fieldDiv Z x = 0 := by
    rw [fieldDiv,(e x (subset_closure hx)).fderiv_eq]
    exact div x hx
  have h : (∫ x in D, first V Z p x) = ∫ x in D, first V B p x := by
    apply setIntegral_congr_fun md
    intro x hx
    simp only [first,total,z x hx]
  have g : (∫ x in D, second V Z p x) = ∫ x in D, second V B p x := by
    apply setIntegral_congr_fun md
    intro x hx
    simp only [second,total,transport,z x hx]
  have m : Load.energy D (frozen V Z) = Load.energy D (frozen V B) := by
    apply setIntegral_congr_fun md
    intro x hx
    have r : (fun y => cross (V y) (Z y)) =ᶠ[𝓝 x] fun y => cross (V y) (B y) := by
      filter_upwards [e x (subset_closure hx)] with y hy
      rw [hy]
    simp only [frozen,fieldCurl,r.fderiv_eq]
  rw [← h,← g,← m]
  refine ⟨(approximate_first md (cv.of_le (by norm_num)) c p a b).congr ?_,
    (approximate_second cp md cv kv c p a b).congr ?_⟩
  · intro x hx
    simp only [stress,total,(e x hx).self_of_nhds]
  intro x hx
  have er : (fun y => ⟪Z y,V y⟫) =ᶠ[𝓝 x] (fun y => ⟪B y,V y⟫) := by
    filter_upwards [e x hx] with y hy
    rw [hy]
  have dr : gradient (fun y => ⟪Z y,V y⟫) x = gradient (fun y => ⟪B y,V y⟫) x := by
    unfold _root_.gradient
    rw [er.fderiv_eq]
  simp only [endFlux,slope,secondFlux,total,transpose,(e x hx).self_of_nhds,dr]

end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
