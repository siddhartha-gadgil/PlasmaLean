/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMildFamily
public import PlasmaLean.Design.CircularMovingGraphRelReactionShell

/-! # Uniform growth and momentum bounds across all activations -/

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

def UnifBurn (x : Zone a c 1) (y : Zone a c 0.9) (v : TraceVacuum l j A B D E)
    (H : Space → Space) (e d : ℝ) : Prop :=
  ∃ M P₀ R : ℝ, 0 < M ∧ 0 < P₀ ∧ 0 < R ∧
    ∀ b : Parameters, b.c = c → b.A = M →
    ∃ N₀ P₁ : ℝ, 0 ≤ N₀ ∧ P₀ ≤ P₁ ∧ ∀ θ : Activation 1,
    ∀ (σ Z W : ℝ) (G : ℝ → Cell → Cell), SourceTerm (charges e) σ Z W G →
    ∀ (T : ℝ) (p : 0 ≤ T),
    ∃ s : Source (charges e) T (b.loss+σ) b.A (N₀+Z) (max P₁ W) (combined b θ G),
      ∀ L, 0 < L → ∃ w u₀, Initialized v H x y e d M P₀ R L w u₀ ∧
        Runs s p (H ∘ Dilation.back L) (L*R) w u₀

variable {i o : CurvedFace} {U V Z W : Set Space} {Ψ : Space ≃ₜ Space} {C : ℝ}

theorem unif_burn (v : TraceVacuum l j A B D E)
    (d₀ : WallData v H μ 512696.52288 461426.870592 b i o U V Z W Ψ C)
    (mem : MemLp H 2 volume)
    (x : Zone a c 1) (y : Zone a c 0.9) (e d : ℝ) (hd : 0 < d) :
    UnifBurn x y v H e d := by
  obtain ⟨M,P,R,m,g,r,z⟩ := torus_launch x y v e d hd
  refine ⟨M,P,R,m,g,r,?_⟩
  intro B _ h
  obtain ⟨N,n,bx⟩ := Rel.Kernel.Local.Reaction.shifted_box B
  refine ⟨N,max P 215000,n,le_max_left _ _,?_⟩
  intro θ σ Q S G w T p
  have ma : 0 < B.A := h.symm ▸ m
  obtain ⟨_,_,⟨j⟩⟩ := reaction_term B θ e
  let j' : SourceTerm (charges e) B.loss N 215000 (reaction B θ) := {
    j with
    growth := n
    box := fun t _ _ hu => bx (Or.inl rfl) θ le_rfl t hu
    reach := fun t r hr u hu =>
      Rel.Kernel.Local.Reaction.shifted_radius B u (Or.inl rfl) θ B.loss t r hr hu }
  have i₀ : P ≤ max (max P 215000) S := (le_max_left _ _).trans (le_max_left _ _)
  let s := (j'.add w).source ma T (max_le_max (le_max_right P 215000) (le_refl S))
  refine ⟨s,?_⟩
  intro L pl
  obtain ⟨f,hf,ef⟩ := z L pl
  obtain ⟨Ω,vac,sub,ej⟩ := d₀.pressure.2.2.1
  obtain ⟨u,hu,eq,l,j⟩ := scaled_initial v vac sub ej i d₀.ref.oi Ψ
    (fun t => congrFun d₀.first t) d₀.inner pl
  have a : Prepared e M P (L*R) f u := ⟨hf,hu,j⟩
  exact ⟨f,u,⟨a,ef,eq,l⟩,
    run_prepared s p (scaled_mem pl mem) i₀ (by rw [h]; exact a)⟩

def UniformWall (a : Preparation) (μ b : ℝ) : CoilRequirement :=
  fun v H => KineticWall a μ b v H ∧
    ∀ {c : ℝ} (x : Zone a c 1) (y : Zone a c 0.9), ∀ e d, 0 < d → UnifBurn x y v H e d

/-- The two pressure levels and the common launch wall are unchanged.
For every positive dilation the coupled kinetic and field equations
hold with the exact reaction and the prescribed regularizations. -/
theorem coil_uniform (μ τ b : ℝ) (hp : 0 < μ) (pt : 0 < τ) (pb : 0 < b) :
    ∃ a : Preparation, a.Sharp ∧
      (∀ c ∈ Icc (52000:ℝ) 52002, ∃ x : Zone a c 1, ∃ y : Zone a c 0.9,
        Homogeneous x ∧ Homogeneous y) ∧
      WeakCoilFamily μ 512696.52288 461426.870592 τ (UniformWall a μ b) := by
  obtain ⟨a,h,z,r⟩ := coil_kinetic μ τ b hp pt pb
  refine ⟨a,h,z,r.finite_energy.mono ?_⟩
  intro K l j A B D E v H g
  refine ⟨g.1,?_⟩
  obtain ⟨i,o,U,V,Z,W,Ψ,C,d,_⟩ := g.1
  exact fun {_} x y => unif_burn v d g.2 x y

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
