/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphShellPeriod
public import PlasmaLean.Design.CircularMovingGraphShellScale
public import PlasmaLean.Design.CircularMovingGraphExteriorSum

/-! # Joint traces with an exterior response operator -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open AmbientShift
open scoped ContDiff

open Metric


open Frequency



open Stress Fields.CylAlgebra

open TraceProduct

variable {J : Type*} [NormedAddCommGroup J] [NormedSpace ℝ J]
    (h : J) (c : ℝ) (A B C D : SurfacePair → VectorModes)
    (T : SurfacePair → J →L[ℝ] VectorModes)

def innerControl (A : SurfacePair → VectorModes) (p : (SurfacePair × ℝ) × J) :=
  A p.1.1

def shellControl (c : ℝ) (B : SurfacePair → VectorModes) (p : (SurfacePair × ℝ) × J) :=
  (1 + p.1.2 * c) • B p.1.1

def outerControl (h : J) (D : SurfacePair → VectorModes) (T : SurfacePair → J →L[ℝ] VectorModes)
    (p : (SurfacePair × ℝ) × J) :=
  D p.1.1 + T p.1.1 (p.2 - h)

theorem smooth_controls (a : ContDiffAt ℝ 1 A 0) (b : ContDiffAt ℝ 1 B 0)
    (d : ContDiffAt ℝ 1 C 0) (e : ContDiffAt ℝ 1 D 0) (t : ContDiffAt ℝ 1 T 0) :
    ContDiffAt ℝ 1 (innerControl A) (0,h) ∧ ContDiffAt ℝ 1 (shellControl c B) (0,h) ∧
    ContDiffAt ℝ 1 (shellControl c C) (0,h) ∧ ContDiffAt ℝ 1 (outerControl h D T) (0,h) := by
  have x : ContDiffAt ℝ 1 (fun p : (SurfacePair × ℝ) × J => p.1.1) (0,h) :=
    contDiffAt_fst.fst
  have s : ContDiffAt ℝ 1 (fun p : (SurfacePair × ℝ) × J => 1 + p.1.2 * c) (0,h) :=
    contDiffAt_const.add (contDiffAt_fst.snd.mul contDiffAt_const)
  exact ⟨a.comp (0,h) x,s.smul (b.comp (0,h) x),s.smul (d.comp (0,h) x),
    (e.comp (0,h) x).add ((t.comp (0,h) x).clm_apply (contDiffAt_snd.sub contDiffAt_const))⟩

theorem outer_incident (o : CurvedFace) (w : J) (Y : Space → Space)
    (eq : ∀ q, vectorEval (s := 18) (by norm_num) q (T 0 w) = Y (o.toTestFace.map q)) :
    o.FieldChange (spectralTrace (s := 18) (by norm_num))
      (shellControl c C) (outerControl h D T) (incidentPath SurfacePair h w) Y := by
  constructor
  · intro q
    exact hasDerivAt_const (0:ℝ) (vectorEval (s := 18) (by norm_num) q ((1 + (0:ℝ)*c) • C 0))
  intro q
  let v := vectorEval (s := 18) (by norm_num) q
  change HasDerivAt (fun s : ℝ => v (D 0 + T 0 (h+s • w-h))) _ 0
  rw [← eq q]
  simp only [add_sub_cancel_left,map_add,map_smul]
  simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const (v (T 0 w))).const_add (v (D 0)))

theorem control_graphs {K : Set Space} {n : ℕ} {i o : CurvedFace} {l : ℝ}
    (L : J →ₗ[ℝ] Jet K n)
    (base : ∀ᶠ x in 𝓝 (0 : SurfacePair),
      i.OnGraphs o l (L h) (synthesis 19 x.1) (synthesis 19 x.2)
        (fun q => vectorEval (s := 18) (by norm_num) q (A x))
        (fun q => vectorEval (s := 18) (by norm_num) q (B x))
        (fun q => vectorEval (s := 18) (by norm_num) q (C x))
        (fun q => vectorEval (s := 18) (by norm_num) q (D x)))
    (response : ∀ᶠ x in 𝓝 (0 : SurfacePair), ∀ w : J,
      ExteriorTrace l (L w) (o.chart (synthesis 19 x.2))
        (fun q => vectorEval (s := 18) (by norm_num) q (T x w))) :
    ∀ᶠ p : (SurfacePair × ℝ) × J in 𝓝 (0,h),
      i.OnGraphs o l (L p.2) (synthesis 19 p.1.1.1) (synthesis 19 p.1.1.2)
        (fun q => vectorEval (s := 18) (by norm_num) q (innerControl A p))
        (fun q => vectorEval (s := 18) (by norm_num) q (shellControl c B p))
        (fun q => vectorEval (s := 18) (by norm_num) q (shellControl c C p))
        (fun q => vectorEval (s := 18) (by norm_num) q (outerControl h D T p)) := by
  have lim : Tendsto (fun p : (SurfacePair × ℝ) × J => p.1.1) (𝓝 (0,h)) (𝓝 0) :=
    (continuous_fst.fst).tendsto _
  filter_upwards [lim.eventually (base.and response)] with p hp
  have eq := exterior_superposition (scale_shell_graphs hp.1 (1 + p.1.2 * c)) (hp.2 (p.2-h))
  rw [← map_add,add_sub_cancel] at eq
  simp only [shellControl,innerControl,outerControl,map_smul,map_add]
  exact eq

theorem control_pressure {i o : CurvedFace} {x : SurfacePair}
    {f g : Label} {X Y Z : Space → Space}
    (inner : (spectralTrace (s := 18) (by norm_num)).PressurePath i A B
      (fun t => t • x) f X Y)
    (outer : (spectralTrace (s := 18) (by norm_num)).PressurePath o C D
      (fun t => t • x) g Y Z) :
    (spectralTrace (s := 18) (by norm_num)).PressurePath i
      (innerControl A) (shellControl c B) (shapePath h x) f X Y ∧
    (spectralTrace (s := 18) (by norm_num)).PressurePath o
      (shellControl c C) (outerControl h D T) (shapePath h x) g Y Z := by
  constructor
  · intro q
    simpa only [innerControl,shellControl,shapePath,zero_mul,add_zero,one_smul] using inner q
  · intro q
    simpa only [shellControl,outerControl,shapePath,zero_mul,add_zero,one_smul,sub_self,map_zero]
      using outer q

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
