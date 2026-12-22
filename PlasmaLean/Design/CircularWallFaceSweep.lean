/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallChangeRate

/-! # Transport of an arbitrary scalar observable across a moving torus -/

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
namespace CurvedFace

def surfaceRate (i : CurvedFace) (Φ : ℝ → Space ≃ₜ Space) (P : Space → ℝ) :=
  ∫ q, i.area q * (P (i.toTestFace.map q) * (i.normalSpeed Φ q).re) ∂cellMeasure

theorem face_sweep (i : CurvedFace) {Φ : ℝ → Space ≃ₜ Space} (m : SmoothPath Φ)
    (out : i.Outward (core i.R i.z)) (axis : circle 0 ∈ core i.R i.z)
    {Ω : Set Space} (op : IsOpen Ω) (sub : range i.toTestFace.map ⊆ Ω)
    {P : Space → ℝ} (cp : ContinuousOn P Ω) :
    ∃ v : ℝ → Label,
      Tendsto (fun s => i.change (v s) P / s) (𝓝[≠] 0) (𝓝 (i.surfaceRate Φ P)) ∧
      ∀ᶠ s in 𝓝[≠] (0:ℝ), i.Changes (v s) (core i.R i.z) (Φ s '' core i.R i.z) ∧
        IntegrableOn P (i.tube '' layer (fun _ => 0) (v s)) ∧
        IntegrableOn P (i.tube '' layer (v s) (fun _ => 0)) := by
  obtain ⟨h,ch,rh,im⟩ := i.closest_graph m axis
  refine ⟨fun s q => h q s,?_,?_⟩
  · have lim := i.change_rate op sub cp ch
    rw [rh] at lim
    simp_rw [i.normal_rate m] at lim
    exact lim
  have ne : circle 0 ∉ range i.toTestFace.map := pathComponentIn_subset axis
  obtain ⟨d,pd,ext⟩ := i.extend_graph (isOpen_compl_singleton (x := circle 0))
    (fun x hx e => ne ((show x = circle 0 from e) ▸ hx))
  obtain ⟨a,ε,pa,pe,go⟩ := changed i.emb (i := i) rfl out
  obtain ⟨b,pb,bd⟩ := i.layer_bound op sub
  have small := fun {δ : ℝ} (p : 0 < δ) => i.graph_small ch.smooth ch.start ch.per p
  filter_upwards [im,ch.per,small pd,small pa,small pe,small pb] with s eq per sd sa se sb
  have cs : ContDiff ℝ 1 (fun q => h q s) := ch.smooth.comp (contDiff_id.prodMk contDiff_const)
  obtain ⟨Ψ,move,fix,close⟩ := ext _ cs.continuous per sd
  obtain ⟨boundary,inside⟩ := graph_image (i := i) (R := i.R) (z := i.z) rfl
    (fix (circle 0) (by simp)) move
  have change := go Ψ _ (close ε pe se) cs per sa boundary
  have z : ∀ _ : Plane, |(0:ℝ)| < b := fun _ => by simpa using pb
  rw [eq,← inside]
  exact ⟨change,bd _ _ z sb P cp,bd _ _ sb z P cp⟩

end CurvedFace

end Persist

end PlasmaLean.Circular.Construction.Flow
