/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallShapeGauss

/-! # Shape variations on the three sides of the two pressure jumps -/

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

structure Side (D : Set Space) (B : Space → Space) : Prop where
  cp : IsCompact (closure D)
  md : MeasurableSet D
  ext : ∃ Ω, IsOpen Ω ∧ closure D ⊆ Ω ∧ ContDiffOn ℝ 1 B Ω
  curl : ∀ x ∈ D, fieldCurl B x = 0
  div : ∀ x ∈ D, fieldDiv B x = 0

theorem Side.variations {D : Set Space} (h : Side D B)
    (cv : ContDiff ℝ 2 V) (kv : HasCompactSupport V) (p : ℝ) :
    Approximates D V (stress V B p) (∫ x in D, first V B p x) ∧
    Approximates D V (endFlux V B p) ((∫ x in D, second V B p x) - Load.energy D (frozen V B)) := by
  obtain ⟨Ω,op,sub,cb⟩ := h.ext
  exact local_variations h.cp h.md cv kv op sub cb h.curl h.div p

theorem Side.cont {D : Set Space} (h : Side D B) :
    ContinuousOn B (closure D) := by
  obtain ⟨_,_,sub,c⟩ := h.ext
  exact c.continuousOn.mono sub

private theorem closed_extension {D Ω : Set Space} (op : IsOpen Ω)
    (sub : closure D ⊆ Ω) (cb : ContDiffOn ℝ 1 B Ω)
    (curl : ∀ x ∈ D, fieldCurl B x = 0) (div : ∀ x ∈ D, fieldDiv B x = 0) :
    (∀ x ∈ closure D, fieldCurl B x = 0) ∧ ∀ x ∈ closure D, fieldDiv B x = 0 := by
  have d := (cb.continuousOn_fderiv_of_isOpen op le_rfl).mono sub
  have z : EqOn (fieldCurl B) 0 D := fun x hx => curl x hx
  have w : EqOn (fieldDiv B) 0 D := fun x hx => div x hx
  have c : ContinuousOn (fieldCurl B) (closure D) := by
    rw [show fieldCurl B = curlCLM ∘ fderiv ℝ B from funext fun x => by
      rw [fieldCurl,Forms.curlOp_eq_curl]; rfl]
    exact curlCLM.continuous.comp_continuousOn d
  have e : ContinuousOn (fieldDiv B) (closure D) := by
    rw [trace_eq]
    exact divergenceCLM.continuous.comp_continuousOn d
  exact ⟨z.of_subset_closure c continuousOn_const subset_closure Subset.rfl,
    w.of_subset_closure e continuousOn_const subset_closure Subset.rfl⟩

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)

theorem inner_side (v : TraceVacuum l j A M G F) : Side (core v.R v.z) v.F :=
  ⟨v.dom.ci,v.dom.oi.measurableSet,⟨v.U,v.coreVac.isOpen,v.dom.first,v.coreVac.contDiffOn⟩,
    v.coreVac.curl_eq_zero,v.coreVac.div_eq_zero⟩

include u

theorem middle_side : Side (core v.S v.w \ core v.R v.z) v.G := by
  have shell : closure (core v.S v.w \ closure (core v.R v.z)) =
      closure (core v.S v.w) \ core v.R v.z := by
    rw [← u.inner,← u.outer,← Ψ.image_closure,← Ψ.image_closure,← image_sdiff Ψ.injective,
      ← image_sdiff Ψ.injective,← Ψ.image_closure]
    exact congrArg (fun s => Ψ '' s) (i.closure_annulus o u.ref.oi u.ref.nest)
  have mid : closure (core v.S v.w \ core v.R v.z) ⊆ closure (core v.S v.w) \ core v.R v.z :=
    closure_minimal (fun _ m => ⟨subset_closure m.1,m.2⟩) (isClosed_closure.sdiff v.dom.oi)
  have z := closed_extension v.shellVac.isOpen (shell.subset.trans v.dom.middle)
    v.shellVac.contDiffOn v.shellVac.curl_eq_zero v.shellVac.div_eq_zero
  rw [shell] at z
  exact ⟨v.dom.co.of_isClosed_subset isClosed_closure (closure_mono sdiff_subset),
    v.dom.oo.measurableSet.diff v.dom.oi.measurableSet,
    ⟨v.V,v.shellVac.isOpen,mid.trans v.dom.middle,v.shellVac.contDiffOn⟩,
    fun _ m => z.1 _ (mid (subset_closure m)),fun _ m => z.2 _ (mid (subset_closure m))⟩

theorem outer_side : Side (W \ core v.S v.w) (H + v.correction.Y) := by
  obtain ⟨Ω,vac,sub,_⟩ := u.pressure.2.2.1
  have inc : closure (W \ core v.S v.w) ⊆ Ω :=
    (closure_mono sdiff_subset).trans (u.wall.inside.trans (interior_subset.trans sub))
  have closed : closure (interior (core v.S v.w)ᶜ) = (core v.S v.w)ᶜ := by
    rw [← u.outer,← image_compl_eq Ψ.bijective,← Ψ.image_interior,← Ψ.image_closure,
      exterior_closed o u.ref.oo]
  obtain ⟨cb,c,d⟩ := WallVacuum.corrected_local vac inc v.correction (fun _ h => h.2) closed
  exact ⟨u.wall.cp.of_isClosed_subset isClosed_closure (closure_mono sdiff_subset),
    u.wall.op.measurableSet.diff v.dom.oo.measurableSet,⟨Ω,vac.isOpen,inc,cb⟩,c,d⟩

theorem balance_sum {X Y Z : Space → Space} {a d e : ℝ} (s : tsupport V ⊆ W)
    (x : Approximates (core v.R v.z) V X a)
    (y : Approximates (core v.S v.w \ core v.R v.z) V Y d)
    (z : Approximates (W \ core v.S v.w) V Z e) :
    a+d+e = (movedFlux Ψ i Y - movedFlux Ψ i X) + (movedFlux Ψ o Z - movedFlux Ψ o Y) := by
  have k : HasCompactSupport V :=
    u.wall.cp.of_isClosed_subset (isClosed_tsupport _) (s.trans subset_closure)
  have sw := u.gap
  have ax := u.ref.nest (subset_closure u.axis)
  rw [← u.inner] at x
  rw [← u.outer,← u.inner,← image_sdiff Ψ.injective] at y
  rw [← u.outer] at z
  rw [← u.outer,← Ψ.image_closure] at sw
  rw [x.inner u.reg u.ref.oi u.axis u.ref.dom.ci,
    y.middle u.reg u.ref.oi u.ref.oo u.axis u.ref.dom.ci u.ref.dom.co u.ref.nest,
    z.outer u.reg u.ref.oo ax u.ref.dom.co u.wall.op sw k s]
  ring

end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
