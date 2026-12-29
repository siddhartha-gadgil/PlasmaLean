/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterShape

/-! # The shape derivative with pressure sampled in physical coordinates -/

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

namespace Slip

open Outer.Affine

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d : ℝ × Space}


def discrepancy (B : Space → Space) (P : ℝ → Space ≃ₜ Space)
    (p γ t : ℝ) (d : ℝ × Space) (x : Space) :=
  load (1+d.1) ((1+d.1)^3) (B x) p γ -
    (1+d.1)^2 * pressure B P p γ t (move d x)

def direction (f : ℝ → ℝ × Space) (t : ℝ) :=
  (speed f t,deriv (fun s => (f s).2) t)

def transfer (Ψ : Space ≃ₜ Space) (o : CurvedFace) (v : TraceVacuum l j A M G F)
    (μ q γ : ℝ) (m : Paths) (t : ℝ) (d e : ℝ × Space) :=
  ∫ y, discrepancy v.G m.shell (μ*q) γ t d (movedPoint Ψ o y) *
    areaRate Ψ o (Outer.Affine.change e) y ∂cellMeasure

include u in
theorem physical_int (a : MotionOn v W m I) (ht : t ∈ I) (h : Shape v m t d)
    (c : ContDiff ℝ 1 X) (γ : ℝ) :
    Integrable (fun y => (-(1+d.1)^2 *
      pressure v.G m.shell (μ*q) γ t (move d (movedPoint Ψ o y))) *
        areaRate Ψ o X y) cellMeasure := by
  obtain ⟨P,k,b⟩ := pressure_cut a.shell (a.shellPos t ht) (middle_side u) (μ*q) γ
  have e : Continuous (movedPoint Ψ o) := u.last.symm ▸ v.dom.outer.contDiff_torusMap.continuous
  have i : ContDiff ℝ 1 (move d) := (contDiff_id.const_smul _).add contDiff_const
  have f : Continuous (areaRate Ψ o X) := (u.reg.area_smooth o).continuous.mul
    ((c.continuous.comp e).inner (u.reg.normal_smooth o).continuous)
  have j : pressure v.G m.shell (μ*q) γ t ∘ move d ∘ movedPoint Ψ o =
      P ∘ move d ∘ movedPoint Ψ o := by
    ext1 y
    apply Eq.symm
    apply b
    have l := mem_image_of_mem (move d) ((Faces.last u).subset (mem_range_self y))
    rw [← h,← shell_image v.dom.oi v.dom.oo v.nested (a.shellImage _ ht)] at l
    rw [u.last,Function.comp_apply]
    exact image_mono (show frontier (core v.S v.w) ⊆ closure (core v.S v.w \ core v.R v.z)
      from fun _ hx => ((shell_face v.dom.oi v.dom.oo v.nested).subset hx).1) l
  have n : Continuous (pressure v.G m.shell (μ*q) γ t ∘ move d ∘ movedPoint Ψ o) :=
    j.symm ▸ k.continuous.comp (i.continuous.comp e)
  exact cell_integrable ((continuous_const.mul n).mul f)

variable (a : Outer.Affine.Comparison (core v.S v.w) W R φ f N)
    (w : Solution v H W μ p q ρ σ γ m I)
    {I' : Set ℝ} (sub : I' ⊆ I) (hn : IsPreconnected I') (z : 0 ∈ I')
    (h : ∀ t ∈ I', Shape v m t (f t))
include u a w sub hn z h

theorem rate (ht : t ∈ I') :
    HasDerivAt (Outer.Affine.potential v H W μ p q γ R f)
      (2 * transfer Ψ o v μ q γ m t (f t) (direction f t)) t := by
  obtain ⟨Y,b,j⟩ := (follows a h).work u w sub hn z ht
  rw [physical u a] at j
  have r := Outer.Affine.Comparison.derivative u a b w.adiabatic
  have k := physical_int u w.motion (sub ht) (h _ ht) (a.material t) γ
  have l := load_integrable u (Rest.motion v W I) (sub ht) (a.material t) 1 γ
  have e := area_int u (a.material t)
  rw [j] at r
  convert r using 1
  congr 1
  rw [transfer,Outer.Affine.power,flux_rate u.reg,← integral_const_mul,← integral_const_mul,
    ← integral_sub k (l.const_mul _),← integral_add (k.sub' (l.const_mul _)) (e.const_mul _)]
  apply integral_congr_ae
  filter_upwards with y
  have z : areaRate Ψ o (Material.velocity R t) y = areaRate Ψ o (Outer.Affine.change (direction f t)) y := by
    rw [areaRate,areaRate,u.last,a.velocity t
      (frontier_subset_closure ((Faces.last u).subset (mem_range_self y)))]
    rfl
  simp only [discrepancy,tractionLoad,rest_jac,load_model (a.scale t),z]
  ring

end Slip

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
