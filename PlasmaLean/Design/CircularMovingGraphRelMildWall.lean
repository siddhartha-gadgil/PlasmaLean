/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelKineticWall
public import PlasmaLean.Design.CircularMovingGraphRelMildPrepared

/-! # Smoothed spatial evolution for the same thick-coil equilibrium -/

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
open Rel.Kernel.Local.Reaction (Parameters Activation)

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A B D E : AnglePoint → Space}
  {μ τ b : ℝ} {a : Preparation} {c : ℝ} {H : Space → Space}

def Initialized (v : TraceVacuum l j A B D E) (H : Space → Space)
    (x : Zone a c 1) (y : Zone a c 0.9) (e d M P R L : ℝ)
    (w : Total) (u₀ : MaxwellGroup.State) : Prop :=
  Prepared e M P (L*R) w u₀ ∧
    Agrees x y (core v.R v.z) (core v.S v.w) d L w ∧
    (∀ᵐ z, u₀ z = magnetic (((v.field H-H) ∘ Dilation.back L) z)) ∧
    ∀ (z : Space) (r : ℝ), Metric.closedBall z r ⊆ Dilation.back L ⁻¹' away v →
      WaveZone.Stationary u₀ z r

def SmoothedBurn (x : Zone a c 1) (y : Zone a c 0.9) (v : TraceVacuum l j A B D E)
    (H : Space → Space) (e d : ℝ) : Prop :=
  ∃ M P₀ R : ℝ, 0 < M ∧ 0 < P₀ ∧ 0 < R ∧
    ∀ b : Parameters, b.c = c → b.A = M → ∀ θ : Activation 1,
    ∀ (σ Z W : ℝ) (G : ℝ → Cell → Cell), SourceTerm (charges e) σ Z W G →
    ∀ (T : ℝ) (p : 0 ≤ T),
    ∃ N P, P₀ ≤ P ∧ ∃ s : Source (charges e) T (b.loss+σ) b.A N P (combined b θ G),
      ∀ L, 0 < L → ∃ w u₀, Initialized v H x y e d M P₀ R L w u₀ ∧
        Runs s p (H ∘ Dilation.back L) (L*R) w u₀

variable {i o : CurvedFace} {U V Z W : Set Space} {Ψ : Space ≃ₜ Space} {C : ℝ}

theorem smoothed_burn (v : TraceVacuum l j A B D E)
    (d₀ : WallData v H μ 512696.52288 461426.870592 b i o U V Z W Ψ C)
    (mem : MemLp H 2 volume)
    (x : Zone a c 1) (y : Zone a c 0.9) (e d : ℝ) (hd : 0 < d) :
    SmoothedBurn x y v H e d := by
  obtain ⟨M,P,R,m,g,r,z⟩ := torus_launch x y v e d hd
  refine ⟨M,P,R,m,g,r,?_⟩
  intro B _ h θ σ Q S G w T p
  have ma : 0 < B.A := h.symm ▸ m
  obtain ⟨N,A,i₀,⟨s⟩⟩ := combined_source e B ma θ w T P
  refine ⟨N,A,i₀,s,?_⟩
  intro L pl
  obtain ⟨f,hf,ef⟩ := z L pl
  obtain ⟨Ω,vac,sub,ej⟩ := d₀.pressure.2.2.1
  obtain ⟨u,hu,eq,l,j⟩ := scaled_initial v vac sub ej i d₀.ref.oi Ψ
    (fun t => congrFun d₀.first t) d₀.inner pl
  have a : Prepared e M P (L*R) f u := ⟨hf,hu,j⟩
  exact ⟨f,u,⟨a,ef,eq,l⟩,
    run_prepared s p (scaled_mem pl mem) i₀ (by rw [h]; exact a)⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
