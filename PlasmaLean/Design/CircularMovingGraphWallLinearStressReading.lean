/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressObserved

/-! # Green normal components and generator for the same chosen labels -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

namespace Stress
open Audit

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    (u : WallData v H μ p q b i o U V D W Ψ C)

variable {ρ σ γ : ℝ}
    (s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1)

variable (r : Evolution u s) (k : Audit.Labels u s)

/-- Every state uses the actual Green normal components on the two sheets,
with matching traces on both sides of the inner sheet. The label convention
takes the inner normal, hence the minus sign for the core. -/
structure Reading : Prop where
  inner : ∀ (x : s.V) (φ : Space → ℝ), ContDiff ℝ 1 φ →
      green (Core v) (coreField v ρ (s.j x)) (r.strain.d₁ x) φ =
        -heightWork (movedPoint Ψ i) (k.f x) φ
  outer : ∀ (x : s.V) (φ : Space → ℝ), ContDiff ℝ 1 φ →
      green (Middle v) (shellField v σ (s.j x)) (r.strain.d₂ x) φ =
        heightWork (movedPoint Ψ i) (k.f x) φ - heightWork (movedPoint Ψ o) (k.g x) φ
  modes : ∀ (x : s.V) (m : FaceMode),
      r.normal.h x m = WallLinear.coefficients i (k.f x) m ∧
      r.normal.g x m = WallLinear.coefficients o (k.g x) m
  core : ∀ x, WeakPair (Core v) v.F (coreField v ρ (s.j x)) (r.strain.d₁ x) (r.strain.B₁ x)
  shell : ∀ x, WeakPair (Middle v) v.G (shellField v σ (s.j x)) (r.strain.d₂ x) (r.strain.B₂ x)
  half : ∀ x, Audit.Half i (k.f x) ∧ Audit.Half o (k.g x)

theorem reading (hr : 0 < ρ) (hs : 0 < σ) : Reading u s r k := by
  have a := Audit.fourier u s r.normal k
  exact ⟨fun x _ c => core_trace u s r.strain k hr x c,
    fun x _ c => shell_trace u s r.strain k hs x c,a,
    core_strain u s r.strain hr,shell_strain u s r.strain hs,
    fun x => ⟨summable_coeff (r.normal.h x) i (fun m => (a x m).1),
      summable_coeff (r.normal.g x) o (fun m => (a x m).2)⟩⟩

/-- Both directions of the generator statement. On the form domain the
spatial generator equation is equivalent to the normal traction laws. -/
structure Generator : Prop where
  graph : ∀ (x z : s.V) (y w : Dilation.KineticSpace v),
    HasDerivAt (fun t => r.flow.run t (x,y)) (z,-w) 0 ↔
      s.j z = y ∧ Audit.Represents s.j x w
  domain : ∀ (x : s.V) (y : Dilation.KineticSpace v),
    DifferentiableAt ℝ (fun t => r.flow.run t (x,y)) 0 ↔
      (∃ w, Audit.Represents s.j x w) ∧ y ∈ range s.j
  equation : ∀ x w, Audit.Represents s.j x w ↔
    Tractions i o Ψ W (Audit.residual u s r.strain k x w)
  traces : ∀ x w, Audit.Represents s.j x w → TensorTraces u s r.strain k x w

theorem generator (pm : 0 < μ) (pp : 0 < p) (pq : 0 < q) (pg : 0 < γ)
    (hr : 0 < ρ) (hs : 0 < σ) :
    Generator u s r k := by
  have m := tractions_iff u s r.strain k hr hs
  exact ⟨fun _ _ _ _ => Audit.generator r.flow,fun _ _ => Audit.domain r.flow,
    fun x w => (m x w).symm,fun x w h =>
      tensors u s r.strain k pm pp pq pg hr hs x w ((m x w).mpr h)⟩

end Stress
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
