/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelCapTraceEscape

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

def Pattern (i o : CurvedFace) (Ψ : Space ≃ₜ Space) (z w : Space) (I J : Set Space) :=
  (∃ q, z = movedPoint Ψ i q ∧ I = insidePlane (movedNormal Ψ i q) w ∧ J = univ) ∨
  (∃ q, z = movedPoint Ψ o q ∧ I = ∅ ∧ J = insidePlane (movedNormal Ψ o q) w) ∨
  ((I = univ ∨ I = ∅) ∧ (J = univ ∨ J = ∅))

theorem selection (u : WallData v H μ p₁ p₂ β i o U V G W Ψ C)
    (p : Tendsto L atTop atTop) (pos : ∀ n, 0 < L n) (y : ℕ → Space) :
    ∃ (φ : ℕ → ℕ) (c d : ℕ → Space) (I J : Set Space), StrictMono φ ∧
      y ∘ φ = center (L ∘ φ) c d ∧
      SideLimit (L ∘ φ) c d (core v.R v.z) I ∧ SideLimit (L ∘ φ) c d (core v.S v.w) J ∧
      ((∃ z w, Tendsto c atTop (𝓝 z) ∧ Tendsto d atTop (𝓝 w) ∧ Pattern i o Ψ z w I J) ∨
        (Tendsto (fun n => ‖c n‖) atTop atTop ∧ d = 0 ∧ I = ∅ ∧ J = ∅)) := by
  rcases split (y:=y) p v.dom.ci with h|⟨φ,c,d,z,w,t,e,m,l,a,b⟩
  case inr =>
    rw [← u.inner,← Ψ.image_frontier] at l
    obtain ⟨x,k,rfl⟩ := l
    obtain ⟨q,rfl⟩ := frontier_core u.ref.oi k
    change Tendsto c atTop (𝓝 (movedPoint Ψ i q)) at a
    obtain ⟨s,r⟩ := inner u (p.comp t.tendsto_atTop) a b m
    rw [planes u.reg] at s
    exact ⟨φ,c,d,_,_,t,e,s,r,.inl ⟨_,_,a,b,.inl ⟨q,rfl,rfl,rfl⟩⟩⟩
  rcases split (y:=y) p v.dom.co with g|⟨φ,c,d,z,w,t,e,m,l,a,b⟩
  case inr =>
    rw [← u.outer,← Ψ.image_frontier] at l
    obtain ⟨x,k,rfl⟩ := l
    obtain ⟨q,rfl⟩ := frontier_core u.ref.oo k
    change Tendsto c atTop (𝓝 (movedPoint Ψ o q)) at a
    obtain ⟨s,r⟩ := outer u (p.comp t.tendsto_atTop) a b m
    rw [planes u.reg] at r
    exact ⟨φ,c,d,_,_,t,e,s,r,.inl ⟨_,_,a,b,.inr (.inl ⟨q,rfl,rfl,rfl⟩)⟩⟩
  obtain ⟨φ,I,J,t,m,n,s,r⟩ := bulk_both h g pos
  rcases bounded_or_infinity (reference L y ∘ φ) with ⟨ψ,z,a,b⟩|a
  · refine ⟨φ ∘ ψ,_,0,I,J,t.comp a,(reference_center (fun n => pos (φ (ψ n)))).symm,
      ?_,?_,.inl ⟨z,0,b,tendsto_const_nhds,.inr (.inr ⟨m,n⟩)⟩⟩
    · exact s.mono fun _ j => a.tendsto_atTop.eventually j
    exact r.mono fun _ j => a.tendsto_atTop.eventually j
  obtain ⟨s₁,s₂⟩ := escaping_sides v (p.comp t.tendsto_atTop) (c:=reference L y ∘ φ) a
  exact ⟨φ,_,0,∅,∅,t,(reference_center (fun n => pos (φ n))).symm,s₁,s₂,.inr ⟨a,rfl,rfl,rfl⟩⟩

variable {α : Preparation} {κ : ℝ} {X : Zone α κ 1} {Y : Zone α κ 0.9}
    {e η M P R C₀ : ℝ} {f : ℕ → Total} {S : ℕ → MaxwellGroup.State}

theorem launch_limits (u : WallData v H μ p₁ p₂ β i o U V G W Ψ C)
    (bd : LaunchCap.Bounds v H C₀) (p : Tendsto L atTop atTop) (pos : ∀ n, 0 < L n)
    (y : ℕ → Space) (init : ∀ n, Initialized v H X Y e η M P R (L n) (f n) (S n)) :
    ∃ (φ : ℕ → ℕ) (I J : Set Space) (Q : Space → MaxwellGroup.Fiber), StrictMono φ ∧
      ((∃ z w, Tendsto (reference (L ∘ φ) (y ∘ φ)) atTop (𝓝 z) ∧
        Pattern i o Ψ z w I J ∧ Q = launchProfile v H z I J) ∨
       (Tendsto (fun n => ‖reference L y (φ n)‖) atTop atTop ∧
        I = ∅ ∧ J = ∅ ∧ Q = 0)) ∧
      ∀ x r, (∃ V : MaxwellGroup.State, (∀ᵐ a, a ∈ ball x r → V a = Q a) ∧
        Tendsto (fun n => localization x r (MaxwellGroup.Kernel.moved (-y (φ n)) (S (φ n))))
          atTop (𝓝 (localization x r V))) ∧
        Tendsto (fun n => ∫ z in ball x r ×ˢ univ,
          ‖f (φ n) (shifted (y (φ n)) z) - particles X Y η I J z‖^2 ∂ν) atTop (𝓝 0) := by
  obtain ⟨φ,c,d,I,J,t,eq,s,r,h⟩ := selection u p pos y
  have pp := p.comp t.tendsto_atTop
  have ini : ∀ n, Initialized v H X Y e η M P R ((L ∘ φ) n) ((f ∘ φ) n) ((S ∘ φ) n) :=
    fun n => init (φ n)
  have part := particle_limit s r ini
  rw [← eq] at part
  rcases h with ⟨z,w,a,b,g⟩|⟨a,rfl,rfl,rfl⟩
  · have l := magnetic_limit v H (tangential u 0).1 bd pp a b s r ini
    rw [← eq] at l
    refine ⟨φ,I,J,_,t,.inl ⟨z,w,?_,g,rfl⟩,fun x r => ⟨l x r,part x r⟩⟩
    rw [eq]
    exact (zoom_limit pp a b 0).congr' (.of_forall fun n => by simp [zoom,reference])
  have l := escaping_launch v bd pp a ini
  rw [← eq] at l
  refine ⟨φ,∅,∅,0,t,.inr ⟨?_,rfl,rfl,rfl⟩,fun x r => ⟨l x r,part x r⟩⟩
  change Tendsto (fun n => ‖reference (L ∘ φ) (y ∘ φ) n‖) atTop atTop
  rw [eq]
  simpa only [reference,center,Pi.zero_apply,add_zero,Dilation.back,Function.comp_apply,
    inv_smul_smul₀ (pos (φ _)).ne'] using a

end PlanarCap
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
