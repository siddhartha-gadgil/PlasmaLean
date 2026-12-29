/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLocalize

/-! # A material test localized at the outer interface -/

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

namespace Affine

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d e : ℝ × Space} {c : Space}


theorem inner_labels {Φ χ : Space ≃ₜ Space} {E : Set Space}
    (i : IsOpen D) (o : IsOpen E) (h : closure D ⊆ E)
    (s : Φ '' (E \ D) = χ '' (E \ D)) (b : x ∈ frontier D) :
    Φ.symm (χ x) ∈ closure D := by
  rw [i.frontier_eq] at b
  have y : χ x ∈ Φ '' (E \ D) := s.symm.subset (mem_image_of_mem _ ⟨h b.1,b.2⟩)
  obtain ⟨z,hz,e⟩ := y
  rw [← e,Homeomorph.symm_apply_apply]
  by_contra j
  have u : z ∈ interior (E \ D) := mem_interior_iff_mem_nhds.mpr
    (mem_of_superset ((o.sdiff isClosed_closure).mem_nhds ⟨hz.1,j⟩)
      (fun _ k => ⟨k.1,fun f => k.2 (subset_closure f)⟩))
  have q := mem_image_of_mem Φ u
  rw [Φ.image_interior,s,← χ.image_interior,e,χ.injective.mem_set_image] at q
  have v := interior_mono (sdiff_subset_compl E D) q
  rw [interior_compl] at v
  exact v b.1

include u

theorem surface_test (a : MotionOn v W m I) (ht : t ∈ I)
    (c : ContDiff ℝ 1 X) (b : EqOn X 0 (closure (core v.R v.z)))
    (g : ContDiff ℝ 1 Z) (f : EqOn Z 0 Wᶜ)
    (e : EqOn X (Z ∘ m.shell t) (range (Forms.torusMap v.S v.w))) :
    Test v W m t 0 (X ∘ (m.shell t).symm) Z := by
  refine ⟨fun _ _ => contDiffAt_const,?_,fun _ _ => g.contDiffAt,?_,?_,f⟩
  · intro y hy
    rw [← (m.shell t).image_closure] at hy
    obtain ⟨x,hx,rfl⟩ := hy
    exact c.contDiffAt.comp _ ((smooth_inverse a.shell
      (a.shellPos _ ht _ hx)).of_le (by norm_num))
  · intro p
    have h := inner_labels v.dom.oi v.dom.oo v.nested (a.shellImage t ht)
      ((Faces.first u).subset (mem_range_self p))
    exact ⟨0,by rw [map_zero,Function.comp_apply,b h,Pi.zero_apply,Pi.zero_apply,sub_self]⟩
  intro p
  have h := mem_image_of_mem (m.gap t) ((Faces.last u).subset (mem_range_self p))
  rw [← shell_image v.dom.oi v.dom.oo v.nested (a.shellImage _ ht)] at h
  obtain ⟨y,hy,r⟩ := h
  refine ⟨0,?_⟩
  rw [map_zero,← r,Function.comp_apply,Homeomorph.symm_apply_apply,
    e ((Faces.last u).symm.subset hy),Function.comp_apply,sub_self]

theorem material_test (a : MotionOn v W m I) (ht : t ∈ I)
    (w : Momentum v W μ p q ρ σ γ m t Y)
    (c : ContDiff ℝ 1 X) (b : EqOn X 0 (closure (core v.R v.z)))
    (g : ContDiff ℝ 1 Z) (f : EqOn Z 0 Wᶜ)
    (e : EqOn X (Z ∘ m.shell t) (range (Forms.torusMap v.S v.w))) :
    (∫ x in core v.S v.w \ core v.R v.z, piolaWork v.G m.shell μ q σ γ t X x) +
    (∫ y in m.gap t '' (W \ core v.S v.w), first Z Y 0 y) = 0 := by
  have k := w _ _ _ (surface_test u a ht c b g f e)
  have i : spatialWork v.F m.inner μ p ρ γ t 0 = 0 := by
    ext x
    simp [spatialWork,first,fieldDiv,divOp]
  rw [piola_spatial (middle_side u).md a.shell (a.shellPos t ht) v.G μ q σ γ
      (fun x _ => c.differentiable one_ne_zero x)]
  simpa only [i,Pi.zero_apply,integral_zero,zero_add] using k

end Affine

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
