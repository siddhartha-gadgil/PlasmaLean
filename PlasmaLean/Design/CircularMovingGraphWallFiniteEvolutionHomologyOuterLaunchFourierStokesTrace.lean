/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFourier

/-! # Shell curl tests and the oriented outer trace -/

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

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace LaunchTest

open Outer.Affine Outer.Slip




variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)

/-- The moved flux convention has a minus sign on the outer component of
the shell boundary. The corresponding vector density is area times n × G. -/
def edgeVector (_u : WallData v H μ p q b i o U J D W Ψ C) (z : Plane) : Space :=
  movedArea Ψ o z • Fields.cross (movedNormal Ψ o z) (v.G (movedPoint Ψ o z))

private theorem edge_pair (Z G n : Space) :
    -⟪Fields.cross Z G,n⟫ = ⟪Fields.cross n G,Z⟫ := by
  simp [Fields.cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three]
  ring

include u

theorem edge_extension :
    ∃ Y : Space → Space, ContDiff ℝ 1 Y ∧
      EqOn Y v.G (core v.S v.w \ core v.R v.z) ∧
      EqOn (fieldCurl Y) 0 (core v.S v.w \ core v.R v.z) ∧
      (∀ z, Y (movedPoint Ψ o z) = v.G (movedPoint Ψ o z)) := by
  have cp : IsCompact (closure (core v.S v.w) \ core v.R v.z) :=
    v.dom.co.of_isClosed_subset (isClosed_closure.sdiff v.dom.oi) sdiff_subset
  obtain ⟨Y,c,_,e⟩ := cut_regular cp v.shellVac.isOpen v.dom.middle
    (by norm_num) v.shellVac.contDiffOn
  refine ⟨Y,c,fun x hx => (e x ⟨subset_closure hx.1,hx.2⟩).self_of_nhds,?_,?_⟩
  · intro x hx
    rw [fieldCurl,(e x ⟨subset_closure hx.1,hx.2⟩).fderiv_eq]
    exact (middle_side u).curl x hx
  intro z
  have h : movedPoint Ψ o z ∈ frontier (core v.S v.w) := by
    rw [← Faces.last u,u.last]
    exact mem_range_self z
  rw [frontier,v.dom.oo.interior_eq] at h
  exact (e _ ⟨h.1,fun k => h.2 (v.dom.nested k)⟩).self_of_nhds

theorem stokes_one {Z : Space → Space} (d : ContDiff ℝ 1 Z)
    (h : EqOn Z 0 (range (Forms.torusMap v.R v.z))) :
    (∫ y in core v.S v.w \ core v.R v.z, ⟪v.G y, fieldCurl Z y⟫) =
      ∫ z, ⟪edgeVector u z, Z (movedPoint Ψ o z)⟫ ∂cellMeasure := by
  obtain ⟨Y,c,e,k,t⟩ := edge_extension u
  let L := fun y => Fields.cross (Z y) (Y y)
  have cl : ContDiff ℝ 1 L := (crossBilinear.contDiff.comp d).clm_apply c
  have z : EqOn L 0 (range (movedPoint Ψ i)) := by
    rw [u.first]
    intro x hx
    simp [L,h hx,← crossBilinear_apply]
  have g := u.reg.shell_stokes i o u.ref.oi u.ref.oo u.axis u.ref.dom.ci
    u.ref.dom.co u.ref.nest L cl z
  rw [image_sdiff Ψ.injective,u.outer,u.inner] at g
  have l : EqOn (fieldDiv L) (fun y => ⟪v.G y,fieldCurl Z y⟫)
      (core v.S v.w \ core v.R v.z) := by
    intro x hx
    unfold L
    rw [curl_div_pair d c,k hx,e hx]
    simp only [Pi.zero_apply,inner_zero_left,sub_zero,real_inner_comm]
  rw [← setIntegral_congr_fun (middle_side u).md l,g,movedFlux,← integral_neg]
  apply integral_congr_ae
  filter_upwards with y
  rw [u.reg.flux_eq,edgeVector,real_inner_smul_left]
  unfold L
  rw [t,← edge_pair,mul_neg,neg_neg]

theorem stokes {Z : Space → Space} (d : ContDiff ℝ 2 Z)
    (h : EqOn Z 0 (range (Forms.torusMap v.R v.z))) :
    (∫ y in core v.S v.w \ core v.R v.z, ⟪v.G y, fieldCurl Z y⟫) =
      ∫ z, ⟪edgeVector u z, Z (movedPoint Ψ o z)⟫ ∂cellMeasure :=
  stokes_one u (d.of_le (by norm_num)) h

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
