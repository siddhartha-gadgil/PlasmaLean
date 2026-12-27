/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallAssemble

/-! # The common-motion second variation of the physical wall energy -/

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

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F}

/-- The pressure faces move under the same ambient displacement. The
magnetic fields are frozen into the two plasma regions. In the displaced
vacuum region only the flux class is fixed. -/
theorem common (u : WallData v H μ p q b i o U J D W Ψ C)
    (pm : 0 < μ) (cv : ContDiff ℝ 2 V) (sw : tsupport V ⊆ W) {γ : ℝ} (hg : 1 < γ) :
  let f := fun q => ⟪V (movedPoint Ψ i q),movedNormal Ψ i q⟫
  let g := fun q => ⟪V (movedPoint Ψ o q),movedNormal Ψ o q⟫
  let I := core v.R v.z
  let O := core v.S v.w
  ∃ T, WallResponse v H W g T ∧
    let Q := wallQuadratic v H i o Ψ W f g V V T μ γ p q
    EnergyPath (W \ O) W V (H+v.correction.Y) μ
      (fun r => ∫ x in I, material V v.F (μ*p) γ r x)
      (fun r => ∫ x in O \ I, material V v.G (μ*q) γ r x) Q ∧
    0 ≤ Q ∧ i.loadHalf f + o.loadHalf g ≤ C*(2*μ*Q) := by
  intro f g I O
  have c : ContDiff ℝ 1 V := cv.of_le (by norm_num)
  have d : WallMotion i o Ψ W f g V V V := ⟨c,c,c,sw,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  obtain ⟨T,r,a⟩ := assemble u pm cv d d.first ((inner_side v).common cv (μ*p) hg)
    ((middle_side u).common cv (μ*q) hg)
  have s := (u.stable f g V V ⟨c,c,d.first,d.inner,d.outer⟩).2 T r γ (by linarith)
  exact ⟨T,r,a,s.1,s.2.2.1⟩

end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
