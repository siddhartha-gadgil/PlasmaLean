/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyExteriorClear
public import PlasmaLean.Design.CircularMovingGraphRelPerturbLimit

/-! # Blow-up at moving points of the corrected interfaces -/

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


open Burn.Operating Bath.Burn
open Bath.Burn.Rel.Kernel



open Rel.Flight.Species Rel.Mild RelBackground MaxwellGroup
open Metric
namespace PlanarCap

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A B D E : AnglePoint → Space}
    {v : TraceVacuum l j A B D E} {H : Space → Space}
    {L : ℕ → ℝ} {y : ℕ → Space}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V G W : Set Space}
    {μ p₁ p₂ β C : ℝ}

variable {α : Preparation} {κ : ℝ} {X : Zone α κ 1} {Y : Zone α κ 0.9}
    {e η M P R C₀ : ℝ} {f : ℕ → Total} {S : ℕ → MaxwellGroup.State}

theorem clear_launch_limits {w : ℕ → Total} {amp : ℕ → ℝ}
    (u : WallData v H μ p₁ p₂ β i o U V G W Ψ C)
    (bd : LaunchCap.Bounds v H C₀) (p : Tendsto L atTop atTop) (pos : ∀ n, 0 < L n)
    (y : ℕ → Space) (init : ∀ n, Initialized v H X Y e η M P R (L n) (f n) (S n))
    (near : ∀ n, Perturb.Near univ (amp n) (f n) (w n)) (vanish : Tendsto amp atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (I J : Set Space) (Q : Space → MaxwellGroup.Fiber), StrictMono φ ∧
      FixedSide (L ∘ φ) (y ∘ φ) (core v.R v.z) I ∧
      FixedSide (L ∘ φ) (y ∘ φ) (core v.S v.w) J ∧
      ((∃ z w, Tendsto (reference (L ∘ φ) (y ∘ φ)) atTop (𝓝 z) ∧
        Pattern i o Ψ z w I J ∧ Q = launchProfile v H z I J) ∨
       (Tendsto (fun n => ‖reference L y (φ n)‖) atTop atTop ∧
        I = ∅ ∧ J = ∅ ∧ Q = 0)) ∧
      ∀ x r, (∃ V : MaxwellGroup.State, (∀ᵐ a, a ∈ ball x r → V a = Q a) ∧
        Tendsto (fun n => localization x r (MaxwellGroup.Kernel.moved (-y (φ n)) (S (φ n))))
          atTop (𝓝 (localization x r V))) ∧
        Tendsto (fun n => ∫ z in ball x r ×ˢ univ,
          ‖w (φ n) (shifted (y (φ n)) z) - particles X Y η I J z‖^2 ∂ν) atTop (𝓝 0) := by
  obtain ⟨φ,c,d,I,J,t,eq,s,r,h⟩ := selection u p pos y
  have pp := p.comp t.tendsto_atTop
  have ini : ∀ n, Initialized v H X Y e η M P R ((L ∘ φ) n) ((f ∘ φ) n) ((S ∘ φ) n) :=
    fun n => init (φ n)
  have part := Perturb.Near.shift_limit (D := fun _ => univ) (δ := amp ∘ φ)
    (w := f ∘ φ) (w' := w ∘ φ) (R := fun n => (L ∘ φ) n * R)
    (fun n => near (φ n)) (vanish.comp t.tendsto_atTop)
    (fun n => (ini n).1.1) (particle_eq s r ini)
  rw [← eq] at part
  have si : FixedSide (L ∘ φ) (y ∘ φ) (core v.R v.z) I := by rw [eq]; exact s
  have so : FixedSide (L ∘ φ) (y ∘ φ) (core v.S v.w) J := by rw [eq]; exact r
  rcases h with ⟨z,w,a,b,g⟩|⟨a,rfl,rfl,rfl⟩
  · have l := magnetic_limit v H (tangential u 0).1 bd pp a b s r ini
    rw [← eq] at l
    refine ⟨φ,I,J,_,t,si,so,.inl ⟨z,w,?_,g,rfl⟩,fun x r => ⟨l x r,part x r⟩⟩
    rw [eq]
    exact (zoom_limit pp a b 0).congr' (.of_forall fun n => by simp [zoom,reference])
  have l := escaping_launch v bd pp a ini
  rw [← eq] at l
  refine ⟨φ,∅,∅,0,t,si,so,.inr ⟨?_,rfl,rfl,rfl⟩,fun x r => ⟨l x r,part x r⟩⟩
  change Tendsto (fun n => ‖reference (L ∘ φ) (y ∘ φ) n‖) atTop atTop
  rw [eq]
  simpa only [reference,center,Pi.zero_apply,add_zero,Dilation.back,Function.comp_apply,
    inv_smul_smul₀ (pos (φ _)).ne'] using a

end PlanarCap
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
